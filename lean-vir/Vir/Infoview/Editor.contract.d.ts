/** Selected native editor members from @leanprover/infoview(-api).
 * Pinned source: leanprover/vscode-lean4 5a25e6abb2e973b4c89a053acc74c479c0bb2e9f.
 * The independent TypeScript probe checks these against the installed declarations.
 */
import type { InitializeResult, Location } from 'vscode-languageserver-protocol';
import type { DependencyList } from 'react';
import type { LeanServerCapabilities } from '@leanprover/infoview-api';

export interface DocumentPosition {
  uri: string;
  line: number;
  character: number;
}
/** Selected static member of the native DocumentPosition namespace. */
export interface DocumentPositionOperations {
  toTdpp(position: DocumentPosition): TextDocumentPositionParams;
}
export interface TextDocumentPositionParams {
  textDocument: { uri: string };
  position: { line: number; character: number };
}
export type TextInsertKind = 'here' | 'above';
export interface EditorEventEmitter<E> {
  current?: E;
  on(handler: (value: E) => void): { dispose(): void };
}
export interface EditorApi {
  copyToClipboard(text: string): Promise<void>;
  insertText(text: string, kind: TextInsertKind, pos?: TextDocumentPositionParams): Promise<void>;
}
export interface EditorConnection {
  readonly api: EditorApi;
  readonly events: {
    serverStopped: EditorEventEmitter<ServerStoppedReason | undefined>;
    serverRestarted: EditorEventEmitter<ServerInitializeResult>;
  };
  revealPosition(pos: DocumentPosition): Promise<void>;
  revealLocation(location: Location): Promise<void>;
}

/** Native $/lean/fileProgress shape; some hosts omit the document version. */
export interface EditorRange {
  start: EditorRangePosition;
  end: EditorRangePosition;
}
export interface EditorRangePosition {
  line: number;
  character: number;
}
export interface FileProgressTextDocument {
  uri: string;
  version?: number;
}
export interface FileProgressProcessingInfo {
  range: EditorRange;
  kind?: 1 | 2;
}
export interface FileProgressParams {
  textDocument: FileProgressTextDocument;
  processing: FileProgressProcessingInfo[];
}
export interface ServerStoppedReason {
  message: string;
  reason: string;
}
export type ServerInitializeResult = InitializeResult<LeanServerCapabilities>;

/** Pinned upstream notification hook used by the typed file-progress adapter. */
export declare function useServerNotificationEffect<T>(
  method: string,
  callback: (params: T) => void,
  deps?: DependencyList,
): void;
/** Pinned upstream event subscription hook used for server lifecycle events. */
export declare function useEvent<T>(
  event: EditorEventEmitter<T>,
  callback: (value: T) => void,
  deps?: DependencyList,
): void;
