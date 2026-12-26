import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { resolve } from 'node:path';

const script = resolve(import.meta.dirname, 'pr-message.sh');

function run(args) {
  return spawnSync('bash', [script, ...args], { encoding: 'utf8' });
}

test('accepts concise plain type: summary titles including repo types like bench and integration', () => {
  for (const title of [
    'feat: expose public dismiss layers on Document',
    'bench: add paired startup comparison',
    'integration: verify downstream widget pin',
  ]) {
    const result = run([
      '--title',
      title,
      '--summary',
      'This PR updates the workflow cleanly.',
      '--change',
      'Keep metadata aligned with CONTRIBUTING.md.',
    ]);
    assert.equal(result.status, 0, result.stderr);
    assert.equal(result.stderr, '');
    assert.match(result.stdout, new RegExp(`^pr_title=${title}$`, 'm'));
    assert.match(result.stdout, new RegExp(`## PR Title\\n${title}\\n`));
    assert.match(
      result.stdout,
      /## PR Body\nThis PR updates the workflow cleanly\.\n\n- Keep metadata aligned with CONTRIBUTING\.md\.\n/,
    );
  }
});

test('rejects scoped type(scope): titles including breaking-change bang syntax', () => {
  for (const title of [
    'feat(browser): add dismiss layer',
    'feat(browser)!: drop legacy helper',
    'fix(bench): tighten timing output',
    'chore(quickstart): pin runtime',
  ]) {
    const result = run(['--title', title]);
    assert.equal(result.status, 2);
    assert.match(result.stderr, /without a '\(scope\)' parenthetical/);
  }
});

test('rejects tool prefixes, malformed type prefixes, bad spacing, and multiline titles', () => {
  const toolPrefix = run(['--title', '[codex] feat: add helper']);
  assert.equal(toolPrefix.status, 2);
  assert.match(toolPrefix.stderr, /tool or generator prefixes/);

  for (const bad of [
    'update files',
    'Feat: capitalized type',
    'feat!: breaking bang',
    'feat:  double space',
    'feat: trailing space ',
    'feat:',
  ]) {
    const result = run(['--title', bad]);
    assert.equal(result.status, 2, `expected rejection for ${JSON.stringify(bad)}`);
    assert.match(result.stderr, /<type>: <summary>/);
  }

  const multiline = run(['--title', 'feat: first line\nsecond line']);
  assert.equal(multiline.status, 2);
  assert.match(multiline.stderr, /single line/);
});

test('warns on stderr only when a valid title exceeds 72 characters', () => {
  const exactTitle = 'feat: ' + 'a'.repeat(66);
  assert.equal(exactTitle.length, 72);
  const exact = run(['--title', exactTitle]);
  assert.equal(exact.status, 0, exact.stderr);
  assert.equal(exact.stderr, '');

  const longTitle = 'feat: ' + 'a'.repeat(67);
  assert.equal(longTitle.length, 73);
  const result = run(['--title', longTitle]);
  assert.equal(result.status, 0, result.stderr);
  assert.match(result.stderr, /warning: PR title is 73 characters/);
  assert.match(result.stdout, new RegExp(`^pr_title=${longTitle}$`, 'm'));
});

test('validates explicit --summary paragraphs', () => {
  const badPrefix = run([
    '--title',
    'docs: clarify PR metadata rules',
    '--summary',
    'Updates PR metadata rules.',
  ]);
  assert.equal(badPrefix.status, 2);
  assert.match(badPrefix.stderr, /must start with "This PR "/);

  const multiline = run([
    '--title',
    'docs: clarify PR metadata rules',
    '--summary',
    'This PR updates docs.\nSecond line.',
  ]);
  assert.equal(multiline.status, 2);
  assert.match(multiline.stderr, /single paragraph/);
});

test('rejects empty or multiline --change bullets', () => {
  for (const bad of [
    '',
    '   ',
    'First line\n## Validation\nRan checks',
    'First line\rSecond line',
  ]) {
    const result = run([
      '--title',
      'docs: clarify PR metadata rules',
      '--change',
      bad,
    ]);
    assert.equal(result.status, 2, `expected rejection for ${JSON.stringify(bad)}`);
    assert.match(result.stderr, /--change must/);
  }
});

test('supports --backport-of with non-main --base and optional --summary', () => {
  const onMain = run(['--title', 'fix: keep runtime alive', '--backport-of', '400']);
  assert.equal(onMain.status, 2);
  assert.match(onMain.stderr, /non-main target/);

  const valid = run([
    '--title',
    'fix: keep runtime alive',
    '--base',
    'release/v4.37.1',
    '--backport-of',
    '400',
  ]);
  assert.equal(valid.status, 0, valid.stderr);
  assert.match(valid.stdout, /This PR backports #400 to release\/v4\.37\.1\./);
  assert.match(valid.stdout, /- Source PR: https:\/\/github\.com\/leanprover\/lean-vir\/pull\/400\./);

  const customSummary = run([
    '--title',
    'fix: keep runtime alive',
    '--base',
    'release/v4.37.1',
    '--backport-of',
    '400',
    '--summary',
    'This PR backports the runtime fix to 4.37.1.',
  ]);
  assert.equal(customSummary.status, 0, customSummary.stderr);
  assert.match(customSummary.stdout, /This PR backports the runtime fix to 4\.37\.1\./);
  assert.match(customSummary.stdout, /- Source PR: https:\/\/github\.com\/leanprover\/lean-vir\/pull\/400\./);

  const badSummary = run([
    '--title',
    'fix: keep runtime alive',
    '--base',
    'release/v4.37.1',
    '--backport-of',
    '400',
    '--summary',
    'Backports the runtime fix.',
  ]);
  assert.equal(badSummary.status, 2);
  assert.match(badSummary.stderr, /must start with "This PR "/);
});
