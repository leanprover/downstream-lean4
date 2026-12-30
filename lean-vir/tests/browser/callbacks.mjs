/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { createServer } from "node:http";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";

import { basePath, distAssetPathContaining, evaluate } from "./harness.mjs";
import {
  defaultPackageFile,
  hostPackageFile,
  wasmPublicFile,
} from "../../scripts/packages/browser-package-config.mjs";
import {
  clickSelector,
  runDemoHostEntry,
  setInputValueAndDispatch,
  waitForBrowserState,
  waitForDocumentTitle,
  waitInBrowser,
} from "./page-actions.mjs";

function textReadyScript(selector, expectedText, trapMessage = null) {
  return `(() => {
    const text = document.querySelector(${JSON.stringify(selector)})?.textContent;
    const status = document.querySelector("#status")?.textContent?.trim();
    const trapped = status === "Trap";
    return {
      ready: text === ${JSON.stringify(expectedText)},
      trap: ${JSON.stringify(trapMessage !== null)} && trapped,
      error: trapped ? ${JSON.stringify(trapMessage)} + ": " + document.querySelector("#dev-result")?.textContent : null,
      value: { text, status },
      text,
      status,
    };
  })()`;
}

function textMatchesScript(selector, regexSource, trapMessage) {
  return `(() => {
    const text = document.querySelector(${JSON.stringify(selector)})?.textContent;
    const status = document.querySelector("#status")?.textContent?.trim();
    const trapped = status === "Trap";
    return {
      ready: new RegExp(${JSON.stringify(regexSource)}).test(text ?? ""),
      trap: trapped,
      error: trapped ? ${JSON.stringify(trapMessage)} + ": " + document.querySelector("#dev-result")?.textContent : null,
      value: { text, status },
      text,
      status,
    };
  })()`;
}

function inputMountedScript(inputSelector, outputSelector, expectedOutput) {
  return `(() => {
    const input = document.querySelector(${JSON.stringify(inputSelector)});
    const output = document.querySelector(${JSON.stringify(outputSelector)});
    const text = output?.textContent;
    return {
      ready: input instanceof HTMLInputElement && text === ${JSON.stringify(expectedOutput)},
      text,
    };
  })()`;
}

async function domBindingsProbeBundle() {
  const bundle = await build({
    entryPoints: [fileURLToPath(new URL(
      "../../web/src/host/vir-dom-host-bindings.js", import.meta.url,
    ))],
    bundle: true,
    format: "iife",
    globalName: "virElementCastProbe",
    platform: "browser",
    write: false,
  });
  return bundle.outputFiles[0].text;
}

export async function smokeBrowserAbortController(cdp) {
  const result = await evaluate(cdp, `${await domBindingsProbeBundle()}
    (() => {
      const bindings = virElementCastProbe.createBrowserEventHostBindings();
      const frame = document.createElement("iframe");
      document.body.appendChild(frame);
      try {
        const local = bindings["browser.abortController.create"]();
        if (!(local instanceof AbortController)) throw new Error("constructor returned a non-native controller");
        const foreign = new frame.contentWindow.AbortController();
        for (const controller of [local, foreign]) {
          const signal = bindings["browser.abortController.getSignal"](controller);
          if (signal !== controller.signal || signal.aborted) throw new Error("signal identity or initial state changed");
          let events = 0;
          signal.addEventListener("abort", () => events++);
          if (bindings["browser.abortController.abort"](controller) !== undefined) throw new Error("abort result changed");
          if (!signal.aborted || events !== 1 || signal.reason.name !== "AbortError") throw new Error("native synchronous abort semantics changed");
          const reason = signal.reason;
          bindings["browser.abortController.abort"](controller);
          if (events !== 1 || signal.reason !== reason || bindings["browser.abortController.getSignal"](controller) !== signal) throw new Error("repeated abort changed signal or reason");
        }
        return true;
      } finally {
        frame.remove();
      }
    })()`);
  assert.equal(result, true);
}

async function generatedForwardsBundle() {
  const bundle = await build({
    entryPoints: [fileURLToPath(new URL(
      "../../web/src/host/generated/browser-forwards.js", import.meta.url,
    ))],
    bundle: true,
    format: "iife",
    globalName: "virGeneratedForwards",
    platform: "browser",
    write: false,
  });
  return bundle.outputFiles[0].text;
}

// Every generated cast, with values it must accept and values of a parent or
// sibling type it must reject. Each value is built in the page and in an iframe.
const castCases = `{
  "browser.element.hasBrand": [[(w) => w.document.createElement("div"), (w) => svg(w, "rect")],
    [(w) => w.document.createTextNode("text"), (w) => w.document]],
  "browser.elementCSSInlineStyle.hasBrand": [
    [(w) => w.document.createElement("div"), (w) => svg(w, "rect"), (w) => w.document.createElementNS(MATHML, "math")],
    [(w) => w.document.createTextNode("text"), (w) => w.document.createElementNS("urn:other", "x")]],
  "browser.htmlElement.hasBrand": [[(w) => w.document.createElement("div")], [(w) => svg(w, "rect")]],
  "browser.htmlAnchorElement.hasBrand": [[(w) => w.document.createElement("a")], [(w) => w.document.createElement("div")]],
  "browser.htmlCanvasElement.hasBrand": [[(w) => w.document.createElement("canvas")], [(w) => w.document.createElement("div")]],
  "browser.htmlDetailsElement.hasBrand": [[(w) => w.document.createElement("details")], [(w) => w.document.createElement("div")]],
  "browser.htmlDivElement.hasBrand": [[(w) => w.document.createElement("div")], [(w) => w.document.createElement("p")]],
  "browser.htmlFormElement.hasBrand": [[(w) => w.document.createElement("form")], [(w) => w.document.createElement("fieldset")]],
  "browser.htmlImageElement.hasBrand": [[(w) => w.document.createElement("img")], [(w) => svg(w, "image")]],
  "browser.htmlVideoElement.hasBrand": [[(w) => w.document.createElement("video")], [(w) => w.document.createElement("audio")]],
  "browser.svgImageElement.hasBrand": [[(w) => svg(w, "image")], [(w) => w.document.createElement("img")]],
  "browser.htmlInputElement.hasBrand": [[(w) => w.document.createElement("input")], [(w) => w.document.createElement("textarea")]],
  "browser.htmlOptionElement.hasBrand": [[(w) => w.document.createElement("option")], [(w) => w.document.createElement("select"), (w) => w.document.createElement("input")]],
  "browser.htmlSelectElement.hasBrand": [[(w) => w.document.createElement("select")], [(w) => w.document.createElement("option"), (w) => w.document.createElement("input")]],
  "browser.svgElement.hasBrand": [[(w) => svg(w, "rect")], [(w) => w.document.createElement("div")]],
  "browser.svgGraphicsElement.hasBrand": [[(w) => svg(w, "rect")], [(w) => svg(w, "linearGradient")]],
  "browser.svgSvgElement.hasBrand": [[(w) => svg(w, "svg")], [(w) => svg(w, "rect")]],
  "browser.customEvent.hasBrand": [[(w) => new w.CustomEvent("x")], [(w) => new w.Event("x")]],
  "browser.focusEvent.hasBrand": [[(w) => new w.FocusEvent("focus")], [(w) => new w.UIEvent("focus")]],
  "browser.keyboardEvent.hasBrand": [[(w) => new w.KeyboardEvent("keydown")], [(w) => new w.UIEvent("keydown")]],
  "browser.errorEvent.hasBrand": [[(w) => new w.ErrorEvent("error")], [(w) => new w.Event("error")]],
  "browser.messageEvent.hasBrand": [[(w) => new w.MessageEvent("message")], [(w) => new w.Event("message")]],
  "browser.messageChannel.hasBrand": [[(w) => closedChannel(w)], [(w) => closedChannel(w).port1]],
  "browser.mouseEvent.hasBrand": [[(w) => new w.MouseEvent("click"), (w) => new w.WheelEvent("wheel")], [(w) => new w.UIEvent("click")]],
  "browser.pointerEvent.hasBrand": [[(w) => new w.PointerEvent("pointerdown")], [(w) => new w.MouseEvent("click")]],
  "browser.popStateEvent.hasBrand": [[(w) => new w.PopStateEvent("popstate")], [(w) => new w.Event("popstate")]],
  "browser.wheelEvent.hasBrand": [[(w) => new w.WheelEvent("wheel")], [(w) => new w.MouseEvent("click")]],
  "browser.domException.hasBrand": [
    [(w) => new w.DOMException("message", "SyntaxError"), (w) => thrown(() => w.document.querySelector("[["))],
    [(w) => new w.Error("message")]],
}`;

export async function smokeBrowserElementCasts(cdp) {
  const result = await evaluate(cdp, `${await generatedForwardsBundle()}
    (() => {
      const MATHML = "http://www.w3.org/1998/Math/MathML";
      const svg = (w, name) => w.document.createElementNS("http://www.w3.org/2000/svg", name);
      const closedChannel = w => {
        const channel = new w.MessageChannel();
        channel.port1.close();
        channel.port2.close();
        return channel;
      };
      const thrown = (action) => { try { action(); } catch (error) { return error; } throw new Error("expected a throw"); };
      const cases = ${castCases};
      const casts = Object.entries(virGeneratedForwards.BROWSER_FORWARDS)
        .filter(([target]) => target.endsWith(".hasBrand"));
      const untested = casts.map(([target]) => target).filter((target) => !(target in cases));
      if (untested.length !== 0 || casts.length !== Object.keys(cases).length) {
        throw new Error("browser cast cases do not match the generated casts: " + untested.join(", "));
      }
      const frame = document.createElement("iframe");
      document.body.appendChild(frame);
      try {
        const foreignWindow = frame.contentWindow;
        if (foreignWindow.Element === Element) throw new Error("expected a separate realm");
        let propertyReads = 0;
        const hostile = new Proxy({}, {
          get() { propertyReads++; throw new Error("unexpected property read"); },
          getPrototypeOf() { propertyReads++; throw new Error("unexpected prototype read"); },
        });
        const spoofed = { ownerDocument: { defaultView: { Element: Object } } };
        let checked = 0;
        for (const [target, hasBrand] of casts) {
          const [accepts, rejects] = cases[target];
          for (const realm of [window, foreignWindow]) {
            for (const make of accepts) {
              const value = make(realm);
              // A spoofing own property must not affect the brand.
              Object.defineProperty(value, "ownerDocument", {
                get() { propertyReads++; throw new Error("must use the native brand"); },
              });
              if (hasBrand(value) !== true) throw new Error(target + " rejected a genuine value");
              const inherited = Object.create(Object.getPrototypeOf(value));
              if (hasBrand(inherited) !== false) throw new Error(target + " accepted an object with only its prototype");
              if (hasBrand(new Proxy(value, {})) !== false) throw new Error(target + " accepted a proxy");
              checked++;
            }
            for (const make of rejects) {
              if (hasBrand(make(realm)) !== false) throw new Error(target + " accepted a value of another type");
              checked++;
            }
          }
          for (const value of [null, undefined, "text", 42, {}, spoofed, hostile]) {
            if (hasBrand(value) !== false) throw new Error(target + " accepted an unbranded value");
          }
        }
        return { casts: casts.length, checked, propertyReads };
      } finally {
        frame.remove();
      }
    })()`);
  assert.deepEqual(result, { casts: 28, checked: 2 * (33 + 32), propertyReads: 0 });
  const formValues = await evaluate(cdp, `${await domBindingsProbeBundle()}
    (() => {
      const formValue = virElementCastProbe.EVENT_BINDINGS["browser.event.formValue"];
      const frame = document.createElement("iframe");
      document.body.appendChild(frame);
      try {
        return [document, frame.contentDocument].map((doc) => {
          const input = doc.createElement("input");
          input.value = "typed";
          const textarea = doc.createElement("textarea");
          textarea.value = "hello";
          const select = doc.createElement("select");
          select.innerHTML = '<option value="a">A</option><option value="b" selected>B</option>';
          const plain = doc.createElement("div");
          return [
            formValue({ currentTarget: input, target: plain }),
            formValue({ target: textarea }),
            formValue({ target: select }),
            formValue({ target: plain }),
          ];
        });
      } finally {
        frame.remove();
      }
    })()`);
  assert.deepEqual(formValues, [
    ["typed", "hello", "b", null],
    ["typed", "hello", "b", null],
  ]);
}

// Every tag in the generated tables creates an element with the promised view.
export async function smokeBrowserTagNames(cdp) {
  const views = await readFile(new URL("../../Vir/Browser/Views.lean", import.meta.url), "utf8");
  const tags = [...views.matchAll(/^instance : (HTML|SVG)Tag "([^"]+)" (\w+) :=/gmu)].map((match) => match.slice(1));
  const result = await evaluate(cdp, `${await generatedForwardsBundle()}
    (() => {
      const namespaces = { HTML: "http://www.w3.org/1999/xhtml", SVG: "http://www.w3.org/2000/svg" };
      const casts = new Map(Object.entries(virGeneratedForwards.BROWSER_FORWARDS)
        .filter(([target]) => target.endsWith(".hasBrand"))
        .map(([target, hasBrand]) => [target.split(".")[1].toLowerCase(), hasBrand]));
      const wrong = ${JSON.stringify(tags)}.filter(([kind, tag, view]) =>
        !casts.get(view.toLowerCase())(document.createElementNS(namespaces[kind], tag)));
      return wrong.map((entry) => entry.join(" "));
    })()`);
  assert.deepEqual(result, []);
  assert.deepEqual([tags.filter(([kind]) => kind === "HTML").length, tags.length], [112, 112 + 63]);
}

// Each documented target gets one real failure. The separate image origin
// makes toDataURL exercise the security failure described by its entry.
const throwCases = `{
  "browser.document.querySelector": () => [document, "[["],
  "browser.document.querySelectorAll": () => [document, "[["],
  "browser.element.querySelector": ({ div }) => [div, "[["],
  "browser.element.querySelectorAll": ({ div }) => [div, "[["],
  "browser.element.closest": ({ div }) => [div, "[["],
  "browser.element.matches": ({ div }) => [div, "[["],
  "browser.document.createElement": () => [document, "a b"],
  "browser.document.createElementNS": () => [document, "http://www.w3.org/1999/xhtml", "a b"],
  "browser.element.setAttribute": ({ div }) => [div, "a b", "x"],
  "browser.domTokenList.add": ({ div }) => [div.classList, ""],
  "browser.domTokenList.remove": ({ div }) => [div.classList, "a b"],
  "browser.domTokenList.toggle": ({ div }) => [div.classList, ""],
  "browser.element.insertAdjacentHTML": ({ div }) => [div, "beforebegin", "<b></b>"],
  // An event that was never initialized fails the same check as one being dispatched.
  "browser.eventTarget.dispatchEvent": () => [new EventTarget(), document.createEvent("Event")],
  "browser.storage.setItem": () => [sessionStorage, "vir-quota", "x".repeat(6 * 1024 * 1024)],
  "browser.window.getLocalStorage": inSandbox,
  "browser.window.getSessionStorage": inSandbox,
  "browser.element.setPointerCapture": ({ div }) => [div, 12345],
  "browser.element.releasePointerCapture": ({ div }) => [div, 12345],
  "browser.history.pushState": ({ frame }) => [frame.history, () => {}, "", null],
  "browser.history.replaceState": ({ frame }) => [frame.history, () => {}, "", null],
  "browser.location.assign": ({ frame }) => [frame.location, "http://["],
  "browser.location.replace": ({ frame }) => [frame.location, "http://["],
  "browser.url.create": () => ["/path", "not a base"],
  "browser.url.createAbsolute": () => ["not a url"],
  "browser.headers.append": () => [new Headers(), "a", "line\\nbreak"],
  "browser.headers.delete": () => [new Headers(), "a b"],
  "browser.headers.get": () => [new Headers(), "a b"],
  "browser.headers.has": () => [new Headers(), "a b"],
  "browser.headers.set": () => [new Headers(), "a b", "x"],
  "browser.response.clone": () => { const used = new Response("x"); used.text(); return [used]; },
  "browser.element.appendChild": ({ div }) => [div, div],
  "browser.node.insertBefore": ({ div, child }) => [div, child, document.createElement("p")],
  "browser.node.removeChild": ({ div, child }) => [div, child],
  "browser.element.replaceChildren": ({ div, child }) => [div, [child, div]],
  "browser.htmlCanvasElement.toDataURL": ({ taintedCanvas }) => [taintedCanvas],
  "browser.canvas2d.getImageData": ({ context }) => [context, 0, 0, 0, 0],
  "browser.canvas2d.createImageData": ({ context }) => [context, 0, 0],
  "browser.htmlInputElement.setSelectionStart": () => [checkbox(), 1],
  "browser.htmlInputElement.setSelectionEnd": () => [checkbox(), 1],
  "browser.htmlInputElement.setSelectionRange": () => [checkbox(), 1, 3],
  "browser.cssStyleDeclaration.setProperty": ({ div }) => {
    document.body.append(div);
    return [getComputedStyle(div), "color", "red"];
  },
}`;

// The other host calls of a documented function, which has one for each number
// of arguments. Each fails with the given name, which its function documents.
const otherThrowCases = `[
  ["browser.domTokenList.toggle", "browser.domTokenList.toggleForce", "InvalidCharacterError",
    ({ div }) => [div.classList, "a b", true]],
  ["browser.htmlCanvasElement.toDataURL", "browser.htmlCanvasElement.toDataURLWithType", "SecurityError",
    ({ taintedCanvas }) => [taintedCanvas, "image/png"]],
  ["browser.htmlCanvasElement.toDataURL", "browser.htmlCanvasElement.toDataURLWithQuality", "SecurityError",
    ({ taintedCanvas }) => [taintedCanvas, undefined, 0.5]],
  ["browser.htmlInputElement.setSelectionRange", "browser.htmlInputElement.setSelectionRangeWithDirection", "InvalidStateError",
    () => [checkbox(), 1, 3, "backward"]],
  ["browser.cssStyleDeclaration.setProperty", "browser.cssStyleDeclaration.setPropertyWithPriority", "NoModificationAllowedError",
    ({ div }) => { document.body.append(div); return [getComputedStyle(div), "color", "red", "important"]; }],
  ["browser.history.pushState", "browser.history.pushStateWithoutUrl", "DataCloneError",
    ({ frame }) => [frame.history, () => {}, ""]],
  ["browser.history.replaceState", "browser.history.replaceStateWithoutUrl", "DataCloneError",
    ({ frame }) => [frame.history, () => {}, ""]],
]`;

export async function smokeBrowserDocumentedThrows(cdp) {
  const { generation } = JSON.parse(await readFile(new URL("../../Vir/Browser.bindings.json", import.meta.url), "utf8"));
  const requests = new Set();
  const fixtureServer = createServer((request, response) => {
    requests.add(request.url);
    if (request.url === "/pixel.svg") {
      response.writeHead(200, { "content-type": "image/svg+xml" });
      response.end('<svg xmlns="http://www.w3.org/2000/svg" width="1" height="1"><rect width="1" height="1"/></svg>');
      return;
    }
    response.writeHead(200, { "content-type": "text/html" });
    response.end("<!doctype html><title>navigation target</title>");
  });
  await new Promise((resolve, reject) =>
    fixtureServer.once("error", reject).listen(0, "127.0.0.1", resolve));
  const otherOrigin = `http://127.0.0.1:${fixtureServer.address().port}`;
  try {
    const sandboxPage = `<!doctype html><script>${(await generatedForwardsBundle()).replaceAll("</", "<\\/")}
      const names = {};
      for (const target of ["browser.window.getScrollY", "browser.window.getLocalStorage", "browser.window.getSessionStorage"]) {
        try { virGeneratedForwards.BROWSER_FORWARDS[target](window); names[target] = null; }
        catch (error) { names[target] = error.name; }
      }
      parent.postMessage(names, "*");
    </script>`;
    const result = await evaluate(cdp, `${await generatedForwardsBundle()}
    (async () => {
      const documented = ${JSON.stringify(generation.throws)};
      const forwards = virGeneratedForwards.BROWSER_FORWARDS;
      // The sandboxed page itself must read its storage. From here, the browser
      // rejects any property of its window, whichever one it is.
      const inSandbox = () => { throw new Error("runs in the sandboxed frame"); };
      const sandboxNames = await new Promise((resolve, reject) => {
        const frame = document.createElement("iframe");
        const finish = (settle, value) => {
          clearTimeout(timeout);
          removeEventListener("message", receive);
          frame.remove();
          settle(value);
        };
        const timeout = setTimeout(() => finish(reject, new Error("sandboxed frame timed out")), 10000);
        const receive = event => { if (event.source === frame.contentWindow) finish(resolve, event.data); };
        addEventListener("message", receive);
        frame.sandbox = "allow-scripts";
        frame.srcdoc = ${JSON.stringify(sandboxPage)};
        document.body.append(frame);
      });
      if (sandboxNames["browser.window.getScrollY"] !== null) throw new Error("the sandboxed frame cannot read its own window");
      const checkbox = () => Object.assign(document.createElement("input"), { type: "checkbox" });
      const cases = ${throwCases};
      const untested = Object.keys(documented).filter((target) => !(target in cases));
      if (untested.length !== 0) throw new Error("untested documented failures: " + untested.join(", "));
      const image = new Image();
      image.src = ${JSON.stringify(otherOrigin)} + "/pixel.svg";
      await image.decode();
      const taintedCanvas = document.createElement("canvas");
      taintedCanvas.getContext("2d").drawImage(image, 0, 0);
      let checked = 0;
      const allCases = [
        ...Object.entries(cases).map(([target, make]) => [target, target, undefined, make]),
        ...${otherThrowCases},
      ];
      for (const [owner, target, expected, make] of allCases) {
        if (!(owner in documented)) throw new Error(owner + " has a case but no documented failure");
        const iframe = document.createElement("iframe");
        document.body.append(iframe);
        const div = document.createElement("div");
        const home = document.createElement("section");
        const child = document.createElement("span");
        home.append(child);
        try {
          const args = make === inSandbox ? [] : make({ div, child, frame: iframe.contentWindow,
            context: document.createElement("canvas").getContext("2d"), taintedCanvas });
          let name;
          if (make === inSandbox) name = sandboxNames[target];
          else try { forwards[target](...args); } catch (error) { name = error?.name; }
          const names = documented[owner].names;
          if (!names.includes(name) || (expected !== undefined && name !== expected)) {
            throw new Error(target + " expected " + (expected ?? names.join(", ")) + ", got " + name);
          }
          if (target === "browser.element.replaceChildren" && child.parentNode === home) {
            throw new Error("replaceChildren no longer moves its children before validating; update its entry");
          }
          if (owner === target) checked++;
        } finally {
          div.remove();
          iframe.remove();
        }
      }
      // The parent can replace its cross-origin child's location. Assigning
      // it with the same receiver and destination must fail.
      const frame = document.createElement("iframe");
      const load = navigate => new Promise((resolve, reject) => {
        const timeout = setTimeout(() => reject(new Error("iframe navigation timed out")), 10000);
        frame.onload = () => { clearTimeout(timeout); resolve(); };
        navigate();
      });
      try {
        frame.src = ${JSON.stringify(otherOrigin)} + "/child";
        await load(() => document.body.append(frame));
        const location = frame.contentWindow.location;
        const url = ${JSON.stringify(otherOrigin)} + "/replaced";
        let assignName;
        try { forwards["browser.location.assign"](location, url); }
        catch (error) { assignName = error?.name; }
        if (assignName !== "SecurityError") throw new Error("unexpected Location.assign outcome " + assignName);
        await load(() => forwards["browser.location.replace"](location, url));
        return checked;
      } finally {
        frame.remove();
      }
    })()`);
    assert.equal(result, Object.keys(generation.throws).length);
    assert.ok(requests.has("/replaced"), "cross-origin replace should navigate the child");
  } finally {
    await new Promise((resolve, reject) => fixtureServer.close((error) => error ? reject(error) : resolve()));
  }
}

// The selection setters take plain numbers because null means 0.
export async function smokeBrowserNullSelection(cdp) {
  const result = await evaluate(cdp, `(() => {
    const read = (change) => {
      const input = document.createElement("input");
      input.value = "hello";
      input.setSelectionRange(1, 3);
      change(input);
      return [input.selectionStart, input.selectionEnd];
    };
    return [null, 0].map((value) => [
      read((input) => { input.selectionStart = value; }),
      read((input) => { input.selectionEnd = value; }),
      read((input) => input.setSelectionRange(value, 2)),
      read((input) => input.setSelectionRange(1, value)),
    ]);
  })()`);
  assert.deepEqual(result[0], result[1]);
  assert.deepEqual(result[0], [[0, 3], [0, 0], [0, 2], [0, 0]]);
}

export async function smokeBrowserCallbacks(cdp, origin) {
  await smokeBrowserAbortController(cdp);
  await smokeBrowserElementCasts(cdp);
  await smokeBrowserTagNames(cdp);
  await smokeBrowserDocumentedThrows(cdp);
  // A real DOMException from the browser reaches Lean, which catches it and continues.
  await runDemoHostEntry(cdp, origin, "HostInterop.invalidSelectorRecovery", {
    runInputs: ["[["],
    expectedResult: "SyntaxError 1",
  });
  await smokeBrowserNullSelection(cdp);
  for (const type of ["text", "checkbox"]) {
    await runDemoHostEntry(cdp, origin, "HostInterop.inputSelection", { runInputs: [type] });
  }
  await runDemoHostEntry(cdp, origin, "HostInterop.querySelectorAllFirstText", {
    runInputs: [".query-all-smoke"],
    expectedResult: "first browser match",
    beforeRunScript: `(() => {
      for (const text of ["first browser match", "second browser match"]) {
        const element = document.createElement("span");
        element.className = "query-all-smoke";
        element.textContent = text;
        document.body.appendChild(element);
      }
      return true;
    })()`,
  });

  await runDemoHostEntry(cdp, origin, "HostInterop.setInlineStyleProperty", {
    runInputs: ["#inline-style-target", "--vir-accent", "tomato"],
    expectedResult: "true",
    beforeRunScript: `(() => {
      const frame = document.createElement("iframe");
      document.body.appendChild(frame);
      const target = frame.contentDocument.createElement("div");
      target.id = "inline-style-target";
      document.body.appendChild(target);
      frame.remove();
      if (target.style instanceof CSSStyleDeclaration) {
        throw new Error("inline-style regression target is not cross-realm");
      }
      return true;
    })()`,
  });
  assert.equal(
    await evaluate(
      cdp,
      `document.querySelector("#inline-style-target")
        .style.getPropertyValue("--vir-accent")`,
    ),
    "tomato",
  );

  await runDemoHostEntry(cdp, origin, "HostInterop.setElementClassList", {
    runInputs: ["#class-list-target", "alpha beta"],
    expectedResult: "true",
    target: {
      id: "class-list-target",
      tag: "div",
    },
  });
  assert.deepEqual(
    await evaluate(
      cdp,
      `(() => {
        const target = document.querySelector("#class-list-target");
        return { className: target.className, tokens: [...target.classList] };
      })()`,
    ),
    { className: "alpha beta", tokens: ["alpha", "beta"] },
  );

  await runDemoHostEntry(cdp, origin, "HostInterop.mountCallbackText", {
    runInputs: ["#callback-smoke-target"],
    expectedResult: "1",
    target: {
      id: "callback-smoke-target",
      tag: "button",
      textContent: "callback:idle",
    },
  });
  await clickSelector(cdp, "#callback-smoke-target");
  const clicked = await waitForBrowserState(
    cdp,
    textReadyScript("#callback-smoke-target", "callback:clicked"),
    { timeoutMessage: "callback click did not update the DOM" },
  );
  assert.deepEqual(clicked, {
    text: "callback:clicked",
    status: "Ready",
  });

  await runDemoHostEntry(cdp, origin, "HostInterop.mountKeyTitle", {
    runInputs: ["#keyboard-event-target"],
    expectedResult: "1",
    target: {
      id: "keyboard-event-target",
      tag: "input",
    },
  });
  await evaluate(cdp, `document.querySelector("#keyboard-event-target")
    .dispatchEvent(new KeyboardEvent("keydown", { key: "Enter" }))`);
  assert.equal(
    await waitForDocumentTitle(
      cdp,
      "Enter",
      "KeyboardEvent.key did not reach the exact Lean binding",
    ),
    "Enter",
  );
  await evaluate(cdp, `(() => {
    const frame = document.createElement("iframe");
    document.body.appendChild(frame);
    try {
      const event = new frame.contentWindow.KeyboardEvent("keydown", {
        key: "ForeignEnter",
      });
      document.querySelector("#keyboard-event-target").dispatchEvent(event);
    } finally {
      frame.remove();
    }
  })()`);
  assert.equal(
    await waitForDocumentTitle(
      cdp,
      "ForeignEnter",
      "cross-realm KeyboardEvent did not pass exact narrowing",
    ),
    "ForeignEnter",
  );
  await evaluate(cdp, `document.querySelector("#keyboard-event-target")
    .dispatchEvent(new Event("keydown"))`);
  assert.equal(
    await waitForDocumentTitle(
      cdp,
      "",
      "ordinary Event did not fail KeyboardEvent narrowing",
    ),
    "",
  );

  await runDemoHostEntry(cdp, origin, "ReactCounter.mount", {
    runInputs: ["#react-smoke-root"],
    target: { id: "react-smoke-root" },
  });
  await waitForBrowserState(
    cdp,
    textReadyScript("#react-counter-button", "react:0", "React counter mount trapped"),
    { timeoutMessage: "React counter did not mount" },
  );
  await clickSelector(cdp, "#react-counter-button", { count: 2 });
  const reactClicked = await waitForBrowserState(
    cdp,
    textMatchesScript("#react-counter-button", "^react:[12]$", "React counter rapid rerender trapped"),
    { timeoutMessage: "React counter click did not rerender" },
  );
  assert.match(reactClicked.text, /^react:[12]$/);
  assert.equal(reactClicked.status, "Ready");

  await runDemoHostEntry(cdp, origin, "ProofWidgetsJsxSubset.mount", {
    runInputs: ["#proofwidgets-jsx-smoke-root"],
    target: { id: "proofwidgets-jsx-smoke-root" },
  });
  const jsxSurface = await waitForBrowserState(cdp, `(() => {
    const surface = document.querySelector("#proofwidgets-jsx-subset");
    const card = document.querySelector("#proofwidgets-jsx-card");
    const badge = document.querySelector("#proofwidgets-jsx-badge-info");
    const rows = document.querySelectorAll("#proofwidgets-jsx-rows > li");
    return {
      ready: surface !== null && card !== null && badge !== null && rows.length === 3,
      value: {
        cardComponent: card?.getAttribute("data-component"),
        badgeText: badge?.textContent?.trim(),
        rowCount: rows.length,
        headline: document.querySelector("#proofwidgets-jsx-headline")?.textContent,
        status: document.querySelector("#status")?.textContent?.trim(),
      },
    };
  })()`, { timeoutMessage: "native ProofWidgets JSX fixture did not mount" });
  assert.deepEqual(jsxSurface, {
    cardComponent: "Card",
    badgeText: "component children",
    rowCount: 3,
    headline: "What, HTML in Lean?!",
    status: "Ready",
  });
  await clickSelector(cdp, "#proofwidgets-jsx-action");
  await waitForDocumentTitle(cdp, "ProofWidgets JSX subset clicked");

  await runDemoHostEntry(cdp, origin, "ReactInput.mountInput", {
    runInputs: ["#react-input-smoke-root"],
    target: { id: "react-input-smoke-root" },
  });
  await waitForBrowserState(
    cdp,
    inputMountedScript("#react-name-input", "#react-name-output", ""),
    { timeoutMessage: "React input did not mount" },
  );
  await setInputValueAndDispatch(cdp, "#react-name-input", "Ada", "input");
  const reactInputChanged = await waitForBrowserState(
    cdp,
    textReadyScript("#react-name-output", "Ada", "React input callback trapped"),
    { timeoutMessage: "React input callback did not rerender" },
  );
  assert.deepEqual(reactInputChanged, {
    text: "Ada",
    status: "Ready",
  });

  await runDemoHostEntry(cdp, origin, "ReactInput.mountChangeInput", {
    runInputs: ["#react-change-smoke-root"],
    target: { id: "react-change-smoke-root" },
  });
  await waitForBrowserState(cdp, `(() => {
    const root = document.querySelector("#react-change-smoke-root");
    const form = document.querySelector("#react-change-widget");
    return {
      ready: form instanceof HTMLFormElement && root !== null,
      hasRoot: root !== null,
      formTag: form?.tagName,
    };
  })()`, { timeoutMessage: "React submit form did not mount" });
  const reactSubmitHandled = await evaluate(cdp, `(() => {
    const form = document.querySelector("#react-change-widget");
    if (!(form instanceof HTMLFormElement)) {
      throw new Error("React submit form did not mount");
    }
    let escapedRoot = false;
    const controller = new AbortController();
    document.body.addEventListener("submit", () => {
      escapedRoot = true;
    }, { once: true, signal: controller.signal });
    const event = new Event("submit", { bubbles: true, cancelable: true });
    const allowed = form.dispatchEvent(event);
    controller.abort();
    return {
      allowed,
      escapedRoot,
      defaultPrevented: event.defaultPrevented,
      status: document.querySelector("#status")?.textContent?.trim(),
    };
  })()`);
  assert.deepEqual(reactSubmitHandled, {
    allowed: false,
    escapedRoot: false,
    defaultPrevented: true,
    status: "Ready",
  });
  await waitForBrowserState(
    cdp,
    inputMountedScript("#react-change-input", "#react-change-output", ""),
    { timeoutMessage: "React change input did not mount" },
  );
  await setInputValueAndDispatch(cdp, "#react-change-input", "Grace", "input", {
    bubbles: true,
    cancelable: true,
  });
  const reactChangeChanged = await waitForBrowserState(
    cdp,
    textReadyScript("#react-change-output", "Grace", "React change input callback trapped"),
    { timeoutMessage: "React change input callback did not rerender" },
  );
  assert.deepEqual(reactChangeChanged, {
    text: "Grace",
    status: "Ready",
  });

  await runDemoHostEntry(cdp, origin, "ReactInput.mountCheckbox", {
    runInputs: ["#react-checkbox-smoke-root"],
    target: { id: "react-checkbox-smoke-root" },
  });
  await waitForBrowserState(
    cdp,
    inputMountedScript("#react-checkbox-input", "#react-checkbox-output", "checked:false"),
    { timeoutMessage: "React checkbox did not mount" },
  );
  await clickSelector(cdp, "#react-checkbox-input");
  const reactCheckboxChanged = await waitForBrowserState(
    cdp,
    textReadyScript("#react-checkbox-output", "checked:true", "React checkbox callback trapped"),
    { timeoutMessage: "React checkbox callback did not rerender" },
  );
  assert.deepEqual(reactCheckboxChanged, {
    text: "checked:true",
    status: "Ready",
  });

  await runDemoHostEntry(cdp, origin, "ReactInput.mountAttributes", {
    runInputs: ["#react-attributes-smoke-root"],
    target: { id: "react-attributes-smoke-root" },
  });
  const reactAttributesDom = await waitForBrowserState(cdp, `(() => {
    const widget = document.querySelector("#react-attributes-widget");
    const label = document.querySelector("#react-attributes-label");
    const input = document.querySelector("#react-attributes-input");
    const output = document.querySelector("#react-attributes-output");
    const ready =
      widget instanceof HTMLElement &&
      label instanceof HTMLLabelElement &&
      input instanceof HTMLInputElement &&
      output instanceof HTMLElement;
    return {
      ready,
      value: ready ? {
        text: document.querySelector("#react-attributes-smoke-root")?.textContent,
        role: widget.getAttribute("role"),
        ariaLabel: widget.getAttribute("aria-label"),
        dataCase: widget.getAttribute("data-case"),
        dataTestId: widget.getAttribute("data-testid"),
        tabIndex: widget.tabIndex,
        className: widget.className,
        color: widget.style.color,
        marginTop: widget.style.marginTop,
        labelFor: label.htmlFor,
        inputName: input.name,
        inputType: input.type,
        checked: input.checked,
        disabled: input.disabled,
        title: output.title,
        status: document.querySelector("#status")?.textContent?.trim(),
      } : null,
      hasWidget: widget !== null,
      hasLabel: label !== null,
      hasInput: input !== null,
      hasOutput: output !== null,
    };
  })()`, { timeoutMessage: "React attributes did not mount" });
  assert.deepEqual(reactAttributesDom, {
    text: "attrs:attrs",
    role: "group",
    ariaLabel: "React attribute fixture",
    dataCase: "attributes",
    dataTestId: "react-attributes",
    tabIndex: 3,
    className: "react-attributes is-mounted",
    color: "rgb(1, 2, 3)",
    marginTop: "4px",
    labelFor: "react-attributes-input",
    inputName: "attributes",
    inputType: "checkbox",
    checked: true,
    disabled: true,
    title: "attribute output",
    status: "Ready",
  });

  await runDemoHostEntry(cdp, origin, "HostInterop.timeoutTitle", {
    runInputs: ["pages-timeout"],
    expectedResult: "1",
  });
  const timeoutTitle = await waitForDocumentTitle(
    cdp,
    "timeout:pages-timeout",
    "setTimeout callback did not update document.title",
  );
  assert.equal(timeoutTitle, "timeout:pages-timeout");

  await runDemoHostEntry(cdp, origin, "HostInterop.animationTitle", {
    runInputs: ["pages-frame"],
    expectedResult: "1",
  });
  const frameTitle = await waitForDocumentTitle(
    cdp,
    "frame:pages-frame",
    "requestAnimationFrame callback did not update document.title",
  );
  assert.equal(frameTitle, "frame:pages-frame");
}

export async function smokeBrowserCallbackCleanup(cdp, origin) {
  await runDemoHostEntry(cdp, origin, "HostInterop.mountAndRemoveCallbackText", {
    runInputs: ["#callback-removed-target"],
    expectedResult: "1",
    target: {
      id: "callback-removed-target",
      tag: "button",
      textContent: "callback:removed-idle",
    },
  });
  await clickSelector(cdp, "#callback-removed-target");
  await waitInBrowser(cdp, 100);
  const removed = await evaluate(cdp, `({
    text: document.querySelector("#callback-removed-target")?.textContent,
    status: document.querySelector("#status")?.textContent?.trim(),
  })`);
  assert.deepEqual(removed, {
    text: "callback:removed-idle",
    status: "Ready",
  });

  await runDemoHostEntry(cdp, origin, "HostInterop.clearTimeoutTitle", {
    runInputs: ["cancelled-timeout"],
    expectedResult: "1",
    beforeRunScript: `document.title = "timeout:cancelled-sentinel"`,
  });
  await waitInBrowser(cdp, 120);
  const clearTimeoutTitle = await evaluate(cdp, "document.title");
  assert.equal(clearTimeoutTitle, "timeout:cancelled-sentinel");

  await runDemoHostEntry(cdp, origin, "HostInterop.cancelAnimationTitle", {
    runInputs: ["cancelled-frame"],
    expectedResult: "1",
    beforeRunScript: `document.title = "frame:cancelled-sentinel"`,
  });
  await waitInBrowser(cdp, 120);
  const cancelFrameTitle = await evaluate(cdp, "document.title");
  assert.equal(cancelFrameTitle, "frame:cancelled-sentinel");

  await runDemoHostEntry(cdp, origin, "HostInterop.mountCallbackText", {
    runInputs: ["#callback-reload-target"],
    expectedResult: "1",
    target: {
      id: "callback-reload-target",
      tag: "button",
      textContent: "callback:reload-idle",
    },
  });
  await evaluate(cdp, `(() => {
    const preset = document.querySelector("#dev-package-preset");
    if (!(preset instanceof HTMLSelectElement)) {
      throw new Error("package preset selector is missing");
    }
    preset.value = ${JSON.stringify(defaultPackageFile)};
    preset.dispatchEvent(new Event("change", { bubbles: true }));
  })()`);
  const reloadedState = await waitForBrowserState(cdp, `(() => {
    const state = {
      status: document.querySelector("#status")?.textContent?.trim(),
      packageName: document.querySelector("#dev-package-name")?.textContent?.trim(),
    };
    return {
      ready: state.status === "Ready" && state.packageName === ${JSON.stringify(defaultPackageFile)},
      value: state,
      ...state,
    };
  })()`, { timeoutMessage: `package preset did not reload ${defaultPackageFile}` });
  await clickSelector(cdp, "#callback-reload-target");
  await waitInBrowser(cdp, 100);
  const reloaded = {
    ...reloadedState,
    text: await evaluate(cdp, `document.querySelector("#callback-reload-target")?.textContent`),
  };
  assert.deepEqual(reloaded, {
    status: "Ready",
    packageName: defaultPackageFile,
    text: "callback:reload-idle",
  });

  const runtimeAsset = await distAssetPathContaining("irPackageSet");
  const disposed = await evaluate(cdp, `new Promise(async (resolve, reject) => {
    try {
      const runtimeModule = await import(${JSON.stringify(`${origin}${basePath}${runtimeAsset}`)});
      const createVirRuntime = runtimeModule.createVirRuntime ??
        Object.values(runtimeModule).find((value) =>
          typeof value === "function" && String(value).includes("irPackageSet"));
      if (typeof createVirRuntime !== "function") {
        throw new Error("built runtime asset does not expose createVirRuntime");
      }
      const packageResponse = await fetch(
        ${JSON.stringify(`${origin}${basePath}${hostPackageFile}`)},
        { cache: "no-store" },
      );
      if (!packageResponse.ok) {
        throw new Error(
          "failed to fetch callback-disposal package: HTTP " + packageResponse.status,
        );
      }
      const runtime = await createVirRuntime({
        wasmUrl: ${JSON.stringify(`${origin}${basePath}${wasmPublicFile}`)},
        irPackageSet: [
          new Uint8Array(await packageResponse.arrayBuffer()),
        ],
      });
      document.title = "dispose:sentinel";
      document.querySelector("#callback-dispose-target")?.remove();
      const target = document.createElement("button");
      target.id = "callback-dispose-target";
      target.textContent = "callback:dispose-idle";
      document.body.append(target);
      runtime.call("HostInterop.mountCallbackText", "#callback-dispose-target");
      runtime.call("HostInterop.delayedTimeoutTitle", "dispose-timeout");
      runtime.call("HostInterop.animationTitle", "dispose-frame");
      runtime.dispose();
      target.click();
      setTimeout(() => resolve({
        text: target.textContent,
        title: document.title,
      }), 160);
    } catch (error) {
      reject(error);
    }
  })`);
  assert.deepEqual(disposed, {
    text: "callback:dispose-idle",
    title: "dispose:sentinel",
  });
}
