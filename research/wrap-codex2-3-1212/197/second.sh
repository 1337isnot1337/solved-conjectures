mkdir -p rescreen
python3 second.py >rescreen/log 2>&1
python3 local.py >rescreen/reg-check
date -u >rescreen/finish
