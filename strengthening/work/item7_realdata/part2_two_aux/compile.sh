#!/bin/bash
set -euo pipefail
source ./env.sh
g++ --version
g++ -std=c++17 -fPIC -shared -O3 -ffp-contract=off -fno-math-errno hull.cpp -o hull.so
