#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
py=${PYTHON:-python}
"$py" -u tables.py > tables.log
g++ -std=c++17 -O3 -Wall -Wextra -pedantic cells.cpp -o cells
./cells > anchors.csv
"$py" grid.py > certificate.log
"$py" capped.py > capped.log
cat tables.log certificate.log capped.log
