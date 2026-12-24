#!/bin/bash
# o2: rebuild the two e4 timing exes (old 254d0428, new 4fade830) one after the other.
B="C:/Users/WINSTO~1/AppData/Local/Temp/claude/s/313291975619/scratchpad/e4"
bash "$B/build.sh" old && bash "$B/build.sh" new && ls -la "$B"/c3_old.exe "$B"/c3_new.exe && echo "o2 built old and new" > "$RUN_DIR/headline.txt"
