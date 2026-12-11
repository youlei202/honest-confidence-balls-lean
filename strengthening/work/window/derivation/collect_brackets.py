"""Combine the independently justified lower and upper endpoints at matching shells."""
import csv
from math import isfinite
from pathlib import Path


def collect(folder):
    bounds = {}
    def add(name, column, lower, guard=0):
        with (folder / name).open() as stream:
            for row in csv.DictReader(stream):
                if not row[column] or not isfinite(float(row[column])):
                    continue
                if column == "height" and float(row["log_Bayes_lower_over_delta"]) < 1e-6:
                    continue
                key = (int(row.get("i",row.get("label"))), int(row["L"]),
                       float(row.get("z",row.get("z_target"))))
                pair = bounds.setdefault(key, [None,None])
                value = float(row[column]) + (-guard if lower else guard)
                slot = 0 if lower else 1
                old = pair[slot]
                if old is None or (value > old[0] if lower else value < old[0]):
                    pair[slot] = (value,name)
    for name in ("finite.csv","finite_fine.csv","finite_z8.csv"):
        add(name,"singleton",True,1e-5)
        add(name,"two_orbit",True,1e-5)
        add(name,"upper",False,1e-5)
    add("revealed_lower.csv","single_orbit_lower",True,1e-8)
    add("revealed_two.csv","two_orbit_lower",True,1e-8)
    for name in ("revealed_upper.csv","revealed_upper_large.csv"):
        add(name,"upper_W",False,1e-8)
    for name in ("mixed_upper.csv","mixed_upper_large.csv","mixed_upper_130.csv"):
        add(name,"rounded_upper",False)
    for name in ("three_state.csv","three_state_fine.csv","three_state_edge.csv","three_state_130.csv"):
        add(name,"height",True,1e-7)
    with (folder / "brackets.csv").open("w") as stream:
        out = csv.writer(stream)
        out.writerow(["i","L","z","lower","upper","lower_source","upper_source"])
        for key,(lo,hi) in sorted(bounds.items()):
            if lo is None or hi is None:
                continue
            assert lo[0] < hi[0]
            out.writerow([*key,lo[0],hi[0],lo[1],hi[1]])


if __name__ == "__main__":
    collect(Path(__file__).resolve().parent)
