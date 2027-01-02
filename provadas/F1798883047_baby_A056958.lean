import Mathlib

def babyseq (i : ℕ) : ℤ :=
  if i % 13 = 12 then
    if (i / 13 + 1) % 4 = 0 then 6 else 5
  else
    30

-- os termos oficiais da OEIS
#guard (List.range 40).map babyseq == ([30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 5, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 5, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 5, 30] : List ℤ)

theorem baby_A056958 (m : ℕ) : (babyseq m - (if (((m : ℤ) + 1) % 52) = 0 then 6 else (if (((m : ℤ) + 1) % 13) = 0 then 5 else 30))) = 0 := by
  dsimp [babyseq]
  split_ifs <;> omega

#print axioms baby_A056958
