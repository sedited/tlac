/^Error: The behavior up to this point is:$/ || /^State 1:/ || /violated by the initial state:$/ { on = 1 }
on && (/^Error: The behavior up to this point is:$/ || /^State [0-9]+:/ || /^Back to state [0-9]+/ || /^\/\\ / || /^[ \t]/ || /^$/ || /violated by the initial state:$/ || (prev ~ /^State [0-9]+:|initial state:$/ && !/^Error|^Finished|^[0-9]+ states/)) { print; prev = $0; next }
on { exit }
