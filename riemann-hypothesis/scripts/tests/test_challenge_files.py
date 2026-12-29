#!/usr/bin/env python3
"""Runs the build-configuration check of `.github/workflows/challenge-files.yml` on small
repositories made here; no network calls.

The check is the Python script in that workflow's `run` step. This file takes it out of the
workflow's text and runs it as the workflow does: with a repository `pr` in the working directory,
and the head commit and the commits the pull request branched off at as arguments.
"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import textwrap
import unittest

WORKFLOW = Path(__file__).resolve().parents[2] / ".github" / "workflows" / "challenge-files.yml"
CHANGED = "changes lakefile.toml other than"
ADDED = "The added requirement"


def script():
    lines = WORKFLOW.read_text().splitlines()
    start = next(i for i, line in enumerate(lines) if line.rstrip().endswith("<<'PY' || status=1"))
    end = next(i for i in range(start + 1, len(lines)) if lines[i].strip() == "PY")
    return textwrap.dedent("\n".join(lines[start + 1:end])) + "\n"


def require(name, git, rev="0" * 40, more=""):
    return f'[[require]]\nname = "{name}"\ngit = {git if git.startswith("{") else json.dumps(git)}\nrev = "{rev}"\n{more}\n'


MATHLIB = require("mathlib", "https://github.com/leanprover-community/mathlib4")
TAUCETI = require("TauCeti", "https://github.com/TauCetiProject/TauCeti")
BATTERIES = require("batteries", "https://github.com/leanprover-community/batteries")


def lakefile(*requires, top='name = "GRH"\nsrcDir = "src"\n', exe="cache"):
    return (f'{top}\n{"".join(requires)}[[lean_lib]]\nname = "Main"\n\n'
            f'[[lean_exe]]\nname = "{exe}"\nroot = "Cache"\n')


def manifest(*urls):
    packages = [{"name": url.rsplit("/", 1)[-1], "type": "git", "url": url, "rev": "0" * 40} for url in urls]
    return json.dumps({"version": "1.1.0", "packagesDir": ".lake/packages", "packages": packages})


URLS = ("https://github.com/leanprover-community/mathlib4", "https://github.com/TauCetiProject/TauCeti")
BASE = lakefile(MATHLIB, TAUCETI)


class BuildConfiguration(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.script = script()

    def check(self, head, *bases, urls=URLS):
        """The check's exit code and output for a pull request whose `lakefile.toml` is `head` and
        that branched off at commits whose `lakefile.toml` are `bases`."""
        with tempfile.TemporaryDirectory() as folder:
            repo = Path(folder, "pr")
            repo.mkdir()

            def git(*args):
                return subprocess.run(["git", "-c", "user.name=test", "-c", "user.email=test@example.com", *args],
                                      cwd=repo, capture_output=True, text=True, check=True).stdout.strip()

            def commit(text, packages):
                (repo / "lakefile.toml").write_text(text)
                (repo / "lake-manifest.json").write_text(manifest(*packages))
                (repo / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n")
                git("add", "-A")
                git("commit", "-q", "--allow-empty", "-m", "files")
                return git("rev-parse", "HEAD")

            git("init", "-q")
            forks = [commit(base, URLS) for base in bases]
            run = subprocess.run([sys.executable, "-I", "-", commit(head, urls), *forks], cwd=folder,
                                 input=self.script, capture_output=True, text=True)
            self.assertIn(run.returncode, (0, 1), run.stderr)
            return run.returncode, run.stdout

    def passes(self, head, *bases, **options):
        code, output = self.check(head, *(bases or (BASE,)), **options)
        self.assertEqual((code, output.count("::error")), (0, 0), output)

    def fails(self, message, head, *bases, **options):
        code, output = self.check(head, *(bases or (BASE,)), **options)
        self.assertEqual(code, 1, output)
        self.assertIn(message, output)
        return output

    def test_what_passed_before_still_passes(self):
        self.passes(BASE)
        self.passes(lakefile(require("mathlib", "https://github.com/leanprover-community/mathlib4", "1" * 40), TAUCETI))
        self.passes(lakefile(MATHLIB, TAUCETI, exe="other"))

    def test_what_failed_before_still_fails(self):
        self.fails(CHANGED, lakefile(MATHLIB, TAUCETI, top='name = "GRH"\nsrcDir = "elsewhere"\n'))
        self.fails("The package package is not a Git repository", BASE, urls=(*URLS, "https://github.com/someone/package"))

    def test_a_requirement_of_a_trusted_repository_may_be_added(self):
        urls = (*URLS, "https://github.com/leanprover-community/batteries")
        for head in (lakefile(MATHLIB, TAUCETI, BATTERIES), lakefile(MATHLIB, BATTERIES, TAUCETI),
                     lakefile(BATTERIES, MATHLIB, TAUCETI)):
            with self.subTest(head=head):
                self.passes(head, urls=urls)
        # One listed by its exact address, and a requirement that only one of two merge bases has.
        self.passes(BASE, lakefile(MATHLIB))
        self.passes(BASE, lakefile(MATHLIB), BASE)
        self.passes(lakefile(MATHLIB, TAUCETI, BATTERIES), lakefile(MATHLIB), BASE, urls=urls)

    def test_an_added_requirement_must_be_plain_and_trusted(self):
        for added in (
                require("package", "https://github.com/someone/package"),
                require("package", "https://github.com/leanprover/../someone/package"),
                require("package", "https://github.com/TauCetiProject/TauCeti.git"),
                require("package", "git@github.com:leanprover-community/batteries"),
                require("batteries", '{ url = "https://github.com/leanprover-community/batteries" }'),
                require("batteries", "https://github.com/leanprover-community/batteries", more='subDir = "inner"'),
                require("batteries", "https://github.com/leanprover-community/batteries", more='scope = "someone"'),
                require("batteries", "https://github.com/leanprover-community/batteries", more='path = "../copy"'),
                '[[require]]\nname = "batteries"\npath = "../copy"\n\n',
                '[[require]]\nname = "batteries"\nscope = "leanprover-community"\n\n',
                '[[require]]\ngit = "https://github.com/leanprover-community/batteries"\n\n',
                require("mathlib", "https://github.com/leanprover-community/batteries"),
                MATHLIB,
        ):
            with self.subTest(added=added):
                output = self.fails(ADDED, lakefile(MATHLIB, TAUCETI, added))
                self.assertNotIn(CHANGED, output)

    def test_the_requirements_already_there_stay(self):
        for head in (
                lakefile(MATHLIB),
                lakefile(TAUCETI, MATHLIB),
                lakefile(MATHLIB, require("TauCeti", "https://github.com/leanprover-community/batteries")),
                lakefile(MATHLIB, require("Other", "https://github.com/TauCetiProject/TauCeti")),
                lakefile(MATHLIB, require("TauCeti", "https://github.com/TauCetiProject/TauCeti", more='subDir = "inner"')),
                lakefile(require("mathlib", "https://github.com/leanprover-community/mathlib4", more='path = "../copy"'), TAUCETI),
                lakefile(MATHLIB, BATTERIES),
        ):
            with self.subTest(head=head):
                self.fails(CHANGED, head)
        # Relative to one of two merge bases.
        self.fails(CHANGED, lakefile(MATHLIB), lakefile(MATHLIB), BASE)


if __name__ == "__main__":
    unittest.main()
