#!/usr/bin/env python3
"""Batching checks for the Tau Ceti cache fetch script, without running Lake.

Run as `python3 -I scripts/tests/test_tauceti_cache_get.py`.
"""
import importlib.util
from pathlib import Path
import unittest
from unittest import mock

SCRIPT = Path(__file__).resolve().parents[1] / "tauceti-cache-get.py"
spec = importlib.util.spec_from_file_location("tauceti_cache_get", SCRIPT)
cache = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cache)


class TaucetiCacheGet(unittest.TestCase):
    def setUp(self):
        self.modules = [f"TauCeti.Module{i}" for i in range(120)]

    def run_main(self, batch_size, lake_codes):
        """Run main() with Lake mocked; return its exit code and the module lists passed to `build`."""
        with (mock.patch.object(cache, "BATCH_SIZE", batch_size),
              mock.patch.object(cache, "check_trusted_files"),
              mock.patch.object(cache, "check_mathlib_pin"),
              mock.patch.object(cache, "imported_modules", return_value=self.modules),
              mock.patch.object(cache, "run_lake", side_effect=lake_codes) as run_lake):
            code = cache.main()
        builds = [call.args[0][2:] for call in run_lake.call_args_list
                  if call.args[0][:2] == ["-q", "build"]]
        return code, builds

    def test_batches_modules_by_fifty(self):
        # The first Lake call fetches the mappings; the others build one batch each.
        code, builds = self.run_main(50, [0, 0, 0, 0])
        self.assertEqual(code, 0)
        self.assertEqual([len(build) for build in builds], [50, 50, 20])
        self.assertEqual([module for build in builds for module in build], self.modules)

    def test_one_build_without_batching(self):
        code, builds = self.run_main(None, [0, 0])
        self.assertEqual(code, 0)
        self.assertEqual(builds, [self.modules])

    def test_runs_every_batch_and_returns_first_error(self):
        code, builds = self.run_main(50, [0, 0, 7, 3])
        self.assertEqual(code, 7)
        self.assertEqual([len(build) for build in builds], [50, 50, 20])


if __name__ == "__main__":
    unittest.main()
