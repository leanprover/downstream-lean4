/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

export function createDOMTokenListHostBindings() {
  return {
    "browser.domTokenList.add": (tokenList, className) =>
      tokenList.add(className),
    "browser.domTokenList.remove": (tokenList, className) =>
      tokenList.remove(className),
    "browser.domTokenList.toggle": (tokenList, className) =>
      tokenList.toggle(className),
    "browser.domTokenList.contains": (tokenList, token) =>
      tokenList.contains(token),
  };
}

export function createBrowserEventHostBindings() {
  return {
    "browser.pointerEvent.fromEvent": (event) =>
      hasNativeGetterBrand(event, globalThis.PointerEvent, "pointerId") ? event : null,
    "browser.mouseEvent.getClientX": (event) => event.clientX,
    "browser.mouseEvent.getClientY": (event) => event.clientY,
    "browser.mouseEvent.fromEvent": (event) =>
      hasNativeGetterBrand(event, globalThis.MouseEvent, "clientX") ? event : null,
    "browser.mouseEvent.getRelatedTarget": (event) => event.relatedTarget,
    "browser.focusEvent.fromEvent": (event) =>
      hasNativeGetterBrand(event, globalThis.FocusEvent, "relatedTarget") ? event : null,
    "browser.focusEvent.getRelatedTarget": (event) => event.relatedTarget,
    "browser.uiEvent.getDetail": (event) => event.detail,
    "browser.eventTarget.addEventListener": (target, event, listener, capture) =>
      target.addEventListener(event, listener, capture),
    "browser.eventTarget.removeEventListener": (target, event, listener, capture) =>
      target.removeEventListener(event, listener, capture),
    "browser.pointerEvent.getButtons": (event) => event.buttons,
    "browser.pointerEvent.getPointerId": (event) => event.pointerId,
    "browser.wheelEvent.fromEvent": (event) =>
      hasNativeGetterBrand(event, globalThis.WheelEvent, "deltaY") ? event : null,
    "browser.wheelEvent.getDeltaX": (event) => event.deltaX,
    "browser.wheelEvent.getDeltaY": (event) => event.deltaY,
    "browser.wheelEvent.getCtrlKey": (event) => event.ctrlKey,
    "browser.abortController.create": () => new AbortController(),
    "browser.abortController.getSignal": (controller) => controller.signal,
    "browser.abortController.abort": (controller) => controller.abort(),
    "js.value.browser.eventListener": (callback) => callback,
    "browser.keyboardEvent.fromEvent": (event) =>
      isKeyboardEvent(event) ? event : null,
    "browser.keyboardEvent.getKey": (event) => event.key,
    "browser.event.target": (event) => event.target,
    "browser.event.currentTarget": (event) => event.currentTarget,
    "browser.eventTarget.asElement": (target) =>
      isElement(target) ? target : null,
    "browser.event.preventDefault": (event) => event.preventDefault(),
    "browser.event.stopPropagation": (event) => event.stopPropagation(),
    "browser.event.formValue": (event) => formControlEventValue(event),
  };
}

export function createBrowserElementHostBindings() {
  return {
    "browser.svgSvgElement.getViewBox": (svg) => svg.viewBox,
    "browser.svgAnimatedRect.getBaseVal": (rect) => rect.baseVal,
    "browser.svgGraphicsElement.getBBox": (element) => element.getBBox(),
    "browser.svgRect.getX": (rect) => rect.x,
    "browser.svgRect.getY": (rect) => rect.y,
    "browser.svgRect.getWidth": (rect) => rect.width,
    "browser.svgRect.getHeight": (rect) => rect.height,
    "browser.svgElement.fromElementNullable": (element) =>
      hasNativeGetterBrand(element, globalThis.SVGElement, "ownerSVGElement") ? element : null,
    "browser.svgSvgElement.fromSVGElementNullable": (element) =>
      hasNativeGetterBrand(element, globalThis.SVGSVGElement, "viewBox") ? element : null,
    "browser.svgGraphicsElement.fromSVGElementNullable": (element) =>
      hasNativeGetterBrand(element, globalThis.SVGGraphicsElement, "transform") ? element : null,
    "browser.element.setPointerCapture": (element, pointerId) => element.setPointerCapture(pointerId),
    "browser.element.releasePointerCapture": (element, pointerId) => element.releasePointerCapture(pointerId),
    "browser.element.fromAny": (value) => (isElement(value) ? value : null),
    "browser.elementCSSInlineStyle.fromElement": (element) =>
      isElementCSSInlineStyle(element) ? element : null,
    "browser.elementCSSInlineStyle.getStyle": (element) => element.style,
    "browser.elementCSSInlineStyle.setStyle": (element, style) => {
      element.style = style;
      return undefined;
    },
    "browser.cssStyleDeclaration.setProperty": (declaration, property, value) =>
      declaration.setProperty(property, value),
    "browser.cssStyleDeclaration.getPropertyValue": (declaration, property) =>
      declaration.getPropertyValue(property),
    "browser.cssStyleDeclaration.removeProperty": (declaration, property) =>
      declaration.removeProperty(property),
    "browser.element.querySelector": (element, selector) =>
      element.querySelector(selector),
    "browser.element.querySelectorAll": (element, selector) =>
      element.querySelectorAll(selector),
    "browser.domParser.create": () => new DOMParser(),
    "browser.domParser.parseFromString": (parser, source, mimeType) =>
      parser.parseFromString(source, mimeType),
    "browser.element.getOuterHTML": (element) => element.outerHTML,
    "browser.element.getTagName": (element) => element.tagName,
    "browser.element.getInnerHTML": (element) => element.innerHTML,
    "browser.element.setInnerHTML": (element, html) => {
      element.innerHTML = html;
      return undefined;
    },
    "browser.element.getTextContent": (element) => element.textContent,
    "browser.element.setTextContent": (element, text) => {
      element.textContent = text;
      return undefined;
    },
    "browser.element.getClassList": (element) => element.classList,
    "browser.element.setClassList": (element, classList) => {
      element.classList = classList;
      return undefined;
    },
    "browser.element.getAttribute": (element, name) =>
      element.getAttribute(name),
    "browser.element.setAttribute": (element, name, value) =>
      element.setAttribute(name, value),
    "browser.element.getBoundingClientRect": (element) =>
      element.getBoundingClientRect(),
    "browser.element.removeAttribute": (element, name) =>
      element.removeAttribute(name),
    "browser.element.getAttributeNames": (element) => element.getAttributeNames(),
    "browser.element.hasAttribute": (element, name) =>
      element.hasAttribute(name),
    "browser.element.matches": (element, selectors) => element.matches(selectors),
    "browser.element.closest": (element, selectors) => element.closest(selectors),
    "browser.node.contains": (parent, other) => parent.contains(other),
    "browser.element.cloneNode": (element, deep) => element.cloneNode(deep),
    "browser.element.replaceChildren": (element, children) =>
      element.replaceChildren(...children),
    "browser.element.getParentElement": (element) => element.parentElement,
    "browser.element.appendChild": (parent, child) => parent.appendChild(child),
    "browser.node.removeChild": (parent, child) => parent.removeChild(child),
    "browser.node.insertBefore": (parent, child, before) => parent.insertBefore(child, before),
    "browser.node.isConnected": (node) => node.isConnected,
    "browser.element.getClientLeft": (element) => element.clientLeft,
    "browser.element.getClientTop": (element) => element.clientTop,
    "browser.element.getScrollLeft": (element) => element.scrollLeft,
    "browser.element.getScrollTop": (element) => element.scrollTop,
    "browser.element.getClientRects": (element) => element.getClientRects(),
    "browser.element.remove": (element) => element.remove(),
    "browser.htmlElement.fromElement": (element) =>
      hasNativeGetterBrand(element, globalThis.HTMLElement, "hidden") ? element : null,
    "browser.htmlElement.getHidden": (element) => element.hidden,
    "browser.htmlElement.setHidden": (element, hidden) => {
      element.hidden = hidden;
    },
    "browser.htmlElement.getDataset": (element) => element.dataset,
    "browser.htmlElement.focus": (element) => element.focus(),
    "browser.htmlElement.blur": (element) => element.blur(),
    "browser.htmlElement.getOffsetParent": (element) => element.offsetParent,
    "browser.htmlOrSvgElement.getTabIndex": (element) => element.tabIndex,
    "browser.htmlOrSvgElement.setTabIndex": (element, value) => {
      element.tabIndex = value;
    },
    "browser.htmlDetailsElement.getOpen": (element) => element.open,
    "browser.htmlDetailsElement.fromElement": (element) =>
      hasNativeGetterBrand(element, globalThis.HTMLDetailsElement, "open") ? element : null,
    "browser.htmlDetailsElement.setOpen": (element, value) => {
      element.open = value;
    },
  };
}

export function createBrowserViewportHostBindings() {
  return {
    "browser.window.getDevicePixelRatio": (window) => window.devicePixelRatio,
    "browser.window.current": () => {
      const current = globalThis.window;
      if (current == null)
        throw new Error("browser.window.current requires a browser window");
      return current;
    },
    "browser.window.getInnerWidth": (window) => window.innerWidth,
    "browser.window.getInnerHeight": (window) => window.innerHeight,
    "browser.window.getScrollX": (window) => window.scrollX,
    "browser.window.getScrollY": (window) => window.scrollY,
    "browser.window.getLocation": (window) => window.location,
    "browser.window.getComputedStyle": (window, element) =>
      window.getComputedStyle(element),
    "browser.location.getHref": (location) => location.href,
    "browser.location.getHash": (location) => location.hash,
    "browser.domRect.getLeft": (rect) => rect.left,
    "browser.domRect.getTop": (rect) => rect.top,
    "browser.domRect.getRight": (rect) => rect.right,
    "browser.domRect.getBottom": (rect) => rect.bottom,
    "browser.domRect.getWidth": (rect) => rect.width,
    "browser.domRect.getHeight": (rect) => rect.height,
    "browser.domRect.getX": (rect) => rect.x,
    "browser.domRect.getY": (rect) => rect.y,
    "browser.domRectList.getLength": (rects) => rects.length,
    "browser.domRectList.item": (rects, index) => rects.item(index),
    "browser.resizeObserver.create": (callback) => new ResizeObserver(callback),
    "browser.resizeObserver.observe": (observer, element) => observer.observe(element),
    "browser.resizeObserver.unobserve": (observer, element) => observer.unobserve(element),
    "browser.resizeObserver.disconnect": (observer) => observer.disconnect(),
    "browser.resizeObserverEntry.getTarget": (entry) => entry.target,
    "browser.resizeObserverEntry.getContentRect": (entry) => entry.contentRect,
  };
}

export function createBrowserFetchHostBindings() {
  return {
    "browser.fetch": (url, init) => globalThis.fetch(url, init),
    "browser.response.getOk": (response) => response.ok,
    "browser.response.getStatus": (response) => response.status,
    "browser.response.text": (response) => response.text(),
    "browser.response.json": (response) => response.json(),
    "browser.url.createAbsolute": (url) => new URL(url),
    "browser.url.create": (relative, base) => new URL(relative, base),
    "browser.url.getHref": (url) => url.href,
    "browser.url.getPathname": (url) => url.pathname,
    "browser.url.getSearch": (url) => url.search,
    "browser.url.getHash": (url) => url.hash,
    "browser.url.setHash": (url, hash) => {
      url.hash = hash;
    },
  };
}

export function createBrowserHtmlInputElementHostBindings() {
  return {
    "browser.htmlInputElement.fromElement": (element) =>
      isInputElement(element) ? element : null,
    "browser.htmlInputElement.getChecked": (input) => input.checked,
    "browser.htmlInputElement.setChecked": (input, checked) => {
      input.checked = checked;
      return undefined;
    },
    "browser.htmlInputElement.getValue": (input) => input.value,
    "browser.htmlInputElement.setValue": (input, value) => {
      input.value = value;
      return undefined;
    },
  };
}

function isElementCSSInlineStyle(value) {
  return typeof value?.style?.setProperty === "function";
}

function isKeyboardEvent(value) {
  return hasNativeGetterBrand(value, globalThis.KeyboardEvent, "key");
}

function isElement(value) {
  return hasNativeGetterBrand(value, globalThis.Element, "tagName");
}

function hasNativeGetterBrand(value, constructor, property) {
  if (typeof constructor !== "function") return false;
  const getter = Object.getOwnPropertyDescriptor(constructor.prototype, property)?.get;
  if (typeof getter !== "function") return false;
  try {
    Reflect.apply(getter, value, []);
    return true;
  } catch {
    return false;
  }
}

function isInputElement(value) {
  return hasNativeGetterBrand(value, globalThis.HTMLInputElement, "value");
}

function isTextAreaElement(value) {
  return (
    typeof globalThis.HTMLTextAreaElement === "function" &&
    value instanceof globalThis.HTMLTextAreaElement
  );
}

function isSelectElement(value) {
  return (
    typeof globalThis.HTMLSelectElement === "function" &&
    value instanceof globalThis.HTMLSelectElement
  );
}

function formControlEventValue(event) {
  const currentValue = formControlValue(event?.currentTarget);
  if (currentValue !== null) return currentValue;
  return formControlValue(event?.target);
}

function formControlValue(value) {
  if (
    !isInputElement(value) &&
    !isTextAreaElement(value) &&
    !isSelectElement(value)
  ) {
    return null;
  }
  return value.value;
}
