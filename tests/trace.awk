function flush() { if (cur != "") print cur; cur = "" }
/^Error: The behavior up to this point is:$/ { flush(); on = 0; print; next }
/^State [0-9]+:/ { flush(); h = $1 " " $2; on = 1; if ($0 ~ /: Stuttering/) { h = h " Stuttering"; on = 0 } print h; next }
/^Back to state [0-9]+/ { flush(); on = 0; s = $0; sub(/:.*/, "", s); print s; next }
/violated by the initial state:$/ { flush(); on = 1; print "State 1:"; next }
on && /^$/ { flush(); on = 0; next }
on && /^[ \t]/ { l = $0; sub(/^[ \t]+/, "", l); cur = cur " " l; next }
on { flush(); cur = $0; next }
END { flush() }
