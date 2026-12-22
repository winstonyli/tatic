#!/bin/bash
# t5 jit: the held-record term (q5_terms2.txt term 4) at d = 600000000 through JitEngine::apply (the engine path, Q5_WHICH=jit).
S="C:/Users/WINSTO~1/AppData/Local/Temp/claude/27cb72438f7e3ef4/d8825919-238b-4ff2-8936-4befd526fedc/scratchpad/t5"
Q5_FILE="$S/q5_terms2.txt" Q5_TERM=4 Q5_D=600000000 Q5_WHICH=jit "$S/t5_tests.exe" --ignored --nocapture q5_run 2>&1 | grep -a "^Q5R"
