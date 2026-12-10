---- MODULE SCtx ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
Z == x - x
Next == x' = 1 - x
C_div == 1 \div Z = 0
Inv_div == x = 1 => C_div
Next_div == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_div /\ x' = 0)
Act_div == [][x = 1 => C_div]_x
C_ovf == 2147483647 + x = 0
Inv_ovf == x = 1 => C_ovf
Next_ovf == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_ovf /\ x' = 0)
Act_ovf == [][x = 1 => C_ovf]_x
C_mod == 1 % Z = 0
Inv_mod == x = 1 => C_mod
Next_mod == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_mod /\ x' = 0)
Act_mod == [][x = 1 => C_mod]_x
C_eq == (1 + Z) = "a"
Inv_eq == x = 1 => C_eq
Next_eq == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_eq /\ x' = 0)
Act_eq == [][x = 1 => C_eq]_x
C_app == <<1>>[x + 1] = 0
Inv_app == x = 1 => C_app
Next_app == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_app /\ x' = 0)
Act_app == [][x = 1 => C_app]_x
C_fapp == [y \in {1} |-> y][x + 1] = 0
Inv_fapp == x = 1 => C_fapp
Next_fapp == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_fapp /\ x' = 0)
Act_fapp == [][x = 1 => C_fapp]_x
C_rec == [a |-> 1].b = Z
Inv_rec == x = 1 => C_rec
Next_rec == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_rec /\ x' = 0)
Act_rec == [][x = 1 => C_rec]_x
C_mem == "a" \in Nat
Inv_mem == x = 1 => C_mem
Next_mem == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_mem /\ x' = 0)
Act_mem == [][x = 1 => C_mem]_x
C_choose == (CHOOSE y \in {1} : y > 1) = Z
Inv_choose == x = 1 => C_choose
Next_choose == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_choose /\ x' = 0)
Act_choose == [][x = 1 => C_choose]_x
C_head == Head(<<>>) = Z
Inv_head == x = 1 => C_head
Next_head == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_head /\ x' = 0)
Act_head == [][x = 1 => C_head]_x
C_len == Len(1 + Z) = 0
Inv_len == x = 1 => C_len
Next_len == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_len /\ x' = 0)
Act_len == [][x = 1 => C_len]_x
C_lt == (1 + Z) < "a"
Inv_lt == x = 1 => C_lt
Next_lt == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_lt /\ x' = 0)
Act_lt == [][x = 1 => C_lt]_x
C_case == (CASE x = 5 -> 1) = 0
Inv_case == x = 1 => C_case
Next_case == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_case /\ x' = 0)
Act_case == [][x = 1 => C_case]_x
C_nb == (1 + Z) /\ TRUE
Inv_nb == x = 1 => C_nb
Next_nb == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_nb /\ x' = 0)
Act_nb == [][x = 1 => C_nb]_x
C_nbif == IF 1 + Z THEN TRUE ELSE FALSE
Inv_nbif == x = 1 => C_nbif
Next_nbif == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_nbif /\ x' = 0)
Act_nbif == [][x = 1 => C_nbif]_x
C_assert == Assert(Z = 1, "boom")
Inv_assert == x = 1 => C_assert
Next_assert == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_assert /\ x' = 0)
Act_assert == [][x = 1 => C_assert]_x
C_enum == \E n \in Nat : n = 1 + Z
Inv_enum == x = 1 => C_enum
Next_enum == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_enum /\ x' = 0)
Act_enum == [][x = 1 => C_enum]_x
C_nonfcn == (1 + Z)[1] = 0
Inv_nonfcn == x = 1 => C_nonfcn
Next_nonfcn == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_nonfcn /\ x' = 0)
Act_nonfcn == [][x = 1 => C_nonfcn]_x
C_cmpmix == {1 + Z, "a"} = {}
Inv_cmpmix == x = 1 => C_cmpmix
Next_cmpmix == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_cmpmix /\ x' = 0)
Act_cmpmix == [][x = 1 => C_cmpmix]_x
C_subseq == SubSeq(<<1>>, 1, 3 + Z) = <<>>
Inv_subseq == x = 1 => C_subseq
Next_subseq == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_subseq /\ x' = 0)
Act_subseq == [][x = 1 => C_subseq]_x
C_except == [(1 + Z) EXCEPT ![1] = 2] = 0
Inv_except == x = 1 => C_except
Next_except == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_except /\ x' = 0)
Act_except == [][x = 1 => C_except]_x
C_plusstr == "a" + Z = 0
Inv_plusstr == x = 1 => C_plusstr
Next_plusstr == (x = 0 /\ x' = 1) \/ (x = 1 /\ C_plusstr /\ x' = 0)
Act_plusstr == [][x = 1 => C_plusstr]_x
====
