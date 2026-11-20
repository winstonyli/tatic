"""Mutation check of check.py: a converter with sub as bvadd and shr1 as bvshl must disagree with the repo."""
import os, sys, runpy
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import smt
smt.BIN["sub"] = "bvadd"
smt.SHIFT["shr1"] = "bvshl"
runpy.run_path(os.path.join(os.path.dirname(os.path.abspath(__file__)), "check.py"), run_name="__main__")
