#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
mkdir -p rerun
python3 audit/bootstrap.py 2>&1 | tee rerun/bootstrap.log
python3 audit/scan.py 2>&1 | tee rerun/source-scan.log
python3 audit/build_deps.py 2>&1 | tee rerun/dependencies.log
python3 audit/project-build.py 2>&1 | tee rerun/project.log
python3 audit/fetch-oeis.py 2>&1 | tee rerun/oeis-download.log
python3 audit/numerical.py 2>&1 | tee rerun/numerical.log
