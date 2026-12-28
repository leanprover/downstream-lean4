/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import test from "node:test";
import { createInfoviewPanelBindings } from "../../web/src/host/vir-infoview-panel-bindings.js";
import { typeScriptDiagnostics } from "../support/typescript-probe.mjs";

test("editor declarations match pinned upstream receivers and results", () => {
  const diagnostics = typeScriptDiagnostics(`
    import { EditorContext } from '../../node_modules/@leanprover/infoview/dist/infoview/contexts';
    import { EditorConnection } from '../../node_modules/@leanprover/infoview/dist/infoview/editorConnection';
    import { DocumentPosition } from '../../node_modules/@leanprover/infoview/dist/infoview/util';
    import { EditorApi, TextInsertKind } from '@leanprover/infoview-api';
    import type { EditorApi as SelectedEditorApi, EditorConnection as SelectedConnection }
      from '../../Vir/Infoview/Editor.contract';
    import { TextDocumentPositionParams } from 'vscode-languageserver-protocol';
    declare global { namespace JSX { type Element = import('react').ReactElement; } }
    const context: import('react').Context<EditorConnection> = EditorContext;
    export function operations(c: EditorConnection, p: DocumentPosition, text: string,
        kind: TextInsertKind, pos: TextDocumentPositionParams | undefined): Promise<void>[] {
      const api: EditorApi = c.api;
      const selected: SelectedEditorApi = api;
      const native: Pick<EditorApi, 'copyToClipboard' | 'insertText'> = selected;
      const selectedConnection: SelectedConnection = c;
      const tdpp: TextDocumentPositionParams = DocumentPosition.toTdpp(p);
      return [c.revealPosition(p), api.copyToClipboard(text),
        api.insertText(text, kind, pos), api.insertText(text, 'here', tdpp)];
    }
  `);
  assert.deepEqual(diagnostics.map(d => String(d.messageText)), []);
});

test("progress and lifecycle declarations match the pinned upstream infoview API", () => {
  const diagnostics = typeScriptDiagnostics(`
    import { useEvent, useServerNotificationEffect } from '../../node_modules/@leanprover/infoview/dist/infoview/util';
    import { EditorContext } from '../../node_modules/@leanprover/infoview/dist/infoview/contexts';
    import type { EditorConnection } from '../../node_modules/@leanprover/infoview/dist/infoview/editorConnection';
    import type { LeanFileProgressParams, LeanFileProgressProcessingInfo, ServerStoppedReason }
      from '@leanprover/infoview-api';
    import type { InitializeResult } from 'vscode-languageserver-protocol';
    import type {
      EditorConnection as SelectedConnection, FileProgressParams, FileProgressProcessingInfo as SelectedProcessing,
      ServerInitializeResult, ServerStoppedReason as SelectedStoppedReason,
    } from '../../Vir/Infoview/Editor.contract';
    const context: import('react').Context<EditorConnection> = EditorContext;
    const connection: EditorConnection = {} as EditorConnection;
    const selected: SelectedConnection = connection;
    const progress: FileProgressParams = {} as LeanFileProgressParams;
    const progressWithNoVersion: FileProgressParams['textDocument']['version'] = undefined;
    const item: SelectedProcessing = {} as LeanFileProgressProcessingInfo;
    const fatalKind: SelectedProcessing['kind'] = 2;
    const stopped: SelectedStoppedReason | undefined = {} as ServerStoppedReason | undefined;
    const restarted: ServerInitializeResult = {} as InitializeResult<import('@leanprover/infoview-api').LeanServerCapabilities>;
    const location: import('vscode-languageserver-protocol').Location = {
      uri: 'file:///Example.lean', range: item.range,
    };
    const reveal: Promise<void> = connection.revealLocation(location);
    useServerNotificationEffect('$/lean/fileProgress', (params: FileProgressParams) => {
      const currentVersion = params.textDocument.version;
      const range = params.processing[0]?.range;
      void currentVersion; void range;
    }, []);
    useEvent(connection.events.serverStopped, (reason: ServerStoppedReason | undefined) => { void reason; }, []);
    useEvent(connection.events.serverRestarted, (result: ServerInitializeResult) => { void result; }, []);
    void selected; void progress; void progressWithNoVersion; void fatalKind; void stopped; void restarted; void reveal; void context;
  `);
  assert.deepEqual(diagnostics.map(d => String(d.messageText)), []);
});

test("editor calls preserve receiver, arguments, Promise identity and rejection", async () => {
  const calls = [];
  const failure = { reason: "denied" };
  const promise = Promise.reject(failure);
  const observed = assert.rejects(promise, error => error === failure);
  const api = {
    copyToClipboard(text) { calls.push([this, text]); return promise; },
    insertText(...args) { calls.push([this, ...args]); return promise; },
  };
  const connection = {
    api,
    revealPosition(position) { calls.push([this, position]); return promise; },
    revealLocation(location) { calls.push([this, location]); return promise; },
  };
  const context = { current: connection };
  const pos = { uri: "file:///Example.lean", line: 1, character: 2 };
  const tdpp = { textDocument: { uri: pos.uri }, position: pos };
  const range = { start: { line: 1, character: 2 }, end: { line: 1, character: 9 } };
  const b = createInfoviewPanelBindings({
    editorContext: context,
    positionToTdpp: p => { assert.equal(p, pos); return tdpp; },
  });
  assert.equal(b["infoview.editorContext"](), context);
  assert.equal(b["infoview.editorConnection.api"](connection), api);
  assert.equal(b["infoview.panelPosition.toTdpp"](pos), tdpp);
  assert.equal(b["infoview.editorConnection.revealPosition"](connection, pos), promise);
  assert.equal(b["infoview.editorConnection.revealLocation"](connection, pos.uri, range), promise);
  assert.equal(b["infoview.editorApi.copyToClipboard"](api, ""), promise);
  assert.equal(b["infoview.editorApi.insertText"](api, "x", b["infoview.textInsertKind.here"](), tdpp), promise);
  assert.equal(b["infoview.editorApi.insertText"](api, "y", b["infoview.textInsertKind.above"](), undefined), promise);
  assert.deepEqual(calls, [
    [connection, pos],
    [connection, { uri: pos.uri, range }],
    [api, ""],
    [api, "x", "here", tdpp],
    [api, "y", "above", undefined],
  ]);
  await observed;
  const thrown = new Error("synchronous host failure");
  assert.throws(() => b["infoview.editorApi.copyToClipboard"]({ copyToClipboard() { throw thrown; } }, "x"), e => e === thrown);
  assert.throws(() => createInfoviewPanelBindings()["infoview.editorContext"](), /upstream/);
});

test("typed progress and server lifecycle bindings preserve upstream payloads", () => {
  const hookCalls = [];
  const progressEvent = { textDocument: { uri: "file:///Example.lean", version: 12 }, processing: [] };
  const stopEvent = { current: undefined };
  const restartEvent = { current: undefined };
  const connection = { events: { serverStopped: stopEvent, serverRestarted: restartEvent } };
  const b = createInfoviewPanelBindings({
    useServerNotificationEffect: (...args) => hookCalls.push(["notification", ...args]),
    useEvent: (...args) => hookCalls.push(["event", ...args]),
  });
  const deps = [connection];
  const progressSeen = [];
  const progressCallback = value => progressSeen.push(value);
  b["infoview.useFileProgressEffect"](progressCallback, deps);
  assert.deepEqual(hookCalls[0], ["notification", "$/lean/fileProgress", progressCallback, deps]);
  hookCalls[0][2](progressEvent);
  assert.equal(progressSeen[0], progressEvent);

  const range = { start: { line: 4, character: 3 }, end: { line: 5, character: 1 } };
  const processing = { range, kind: 2 };
  progressEvent.processing.push(processing);
  assert.equal(b["infoview.fileProgressParams.textDocument"](progressEvent), progressEvent.textDocument);
  assert.equal(b["infoview.fileProgressParams.processing"](progressEvent), progressEvent.processing);
  assert.equal(b["infoview.fileProgressTextDocument.uri"](progressEvent.textDocument), progressEvent.textDocument.uri);
  assert.equal(b["infoview.fileProgressTextDocument.version"](progressEvent.textDocument), 12);
  assert.equal(b["infoview.fileProgressProcessingInfo.range"](processing), range);
  assert.equal(b["infoview.fileProgressProcessingInfo.kind"](processing), 2);
  assert.equal(b["infoview.fileProgressProcessingInfo.isFatal"](processing), true);
  assert.equal(b["infoview.fileProgressProcessingInfo.isFatal"]({ range }), false);
  assert.equal(b["infoview.editorRange.start"](range), range.start);
  assert.equal(b["infoview.editorRange.end"](range), range.end);
  assert.equal(b["infoview.editorRangePosition.line"](range.start), 4);
  assert.equal(b["infoview.editorRangePosition.character"](range.start), 3);

  const noVersion = { uri: progressEvent.textDocument.uri };
  assert.equal(b["infoview.fileProgressTextDocument.version"](noVersion), undefined);
  const stopSeen = [];
  const stopCallback = value => stopSeen.push(value);
  b["infoview.editorConnection.useServerStoppedEffect"](connection, stopCallback, deps);
  const restartSeen = [];
  const restartCallback = value => restartSeen.push(value);
  b["infoview.editorConnection.useServerRestartedEffect"](connection, restartCallback, deps);
  assert.deepEqual(hookCalls[1], ["event", stopEvent, stopCallback, deps]);
  assert.deepEqual(hookCalls[2], ["event", restartEvent, restartCallback, deps]);
  stopCallback(undefined);
  const reason = { message: "Lean server stopped", reason: "worker crashed" };
  stopCallback(reason);
  assert.equal(b["infoview.serverStoppedReason.message"](reason), reason.message);
  assert.equal(b["infoview.serverStoppedReason.reason"](reason), reason.reason);
  assert.deepEqual(stopSeen, [undefined, reason]);
  const initialized = { capabilities: { rpcProvider: {} } };
  restartCallback(initialized);
  assert.deepEqual(restartSeen, [initialized]);

  const termRange = { start: { line: 7, character: 0 }, end: { line: 7, character: 4 } };
  assert.equal(b["infoview.interactiveTermGoal.range"]({ range: termRange }), termRange);
  assert.equal(b["infoview.interactiveTermGoal.range"]({}), undefined);
});
