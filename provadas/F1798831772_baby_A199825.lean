import Mathlib

def words : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (words n).flatMap (fun w => [(-1) :: w, 0 :: w, 1 :: w])

def fine : List ℤ → Bool
  | a :: b :: w => decide (a + b ≠ 0) && fine (b :: w)
  | _ => true

def babyseq (i : ℕ) : ℤ :=
  (((words (i + 3)).countP (fun w => fine w && decide (w.sum = 0)) : ℕ) : ℤ)

-- os termos oficiais da OEIS
#guard (List.range 8).map babyseq == ([2, 4, 4, 10, 22, 34, 66, 138] : List ℤ)

-- cc m c s: fine words of length m + 1 that start with c and have sum s
def cc (m : ℕ) (c s : ℤ) : ℤ :=
  (((words m).countP (fun w => fine (c :: w) && decide ((c :: w).sum = s)) : ℕ) : ℤ)

def kk (m : ℕ) (c d s : ℤ) : ℤ :=
  (((words m).countP (fun w => fine (c :: d :: w) && decide ((c :: d :: w).sum = s)) : ℕ) : ℤ)

def t (m : ℕ) (s : ℤ) : ℤ := cc m (-1) s + cc m 0 s + cc m 1 s

theorem flat (p : List ℤ → Bool) (l : List (List ℤ)) :
    (l.flatMap (fun w => [(-1) :: w, 0 :: w, 1 :: w])).countP p
      = l.countP (fun w => p ((-1) :: w)) + l.countP (fun w => p (0 :: w)) + l.countP (fun w => p (1 :: w)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.countP_append, List.countP_cons, List.countP_nil, ih]
    ring

theorem fine_cons (c d : ℤ) (w : List ℤ) : fine (c :: d :: w) = (decide (c + d ≠ 0) && fine (d :: w)) := by
  first | rfl | rw [fine] | simp [fine]

theorem fine_one (c : ℤ) : fine [c] = true := by
  first | rfl | simp [fine]

theorem cc_succ (m : ℕ) (c s : ℤ) : cc (m + 1) c s = kk m c (-1) s + kk m c 0 s + kk m c 1 s := by
  have h : (words (m + 1)).countP (fun w => fine (c :: w) && decide ((c :: w).sum = s))
      = (words m).countP (fun w => fine (c :: (-1) :: w) && decide ((c :: (-1) :: w).sum = s))
        + (words m).countP (fun w => fine (c :: 0 :: w) && decide ((c :: 0 :: w).sum = s))
        + (words m).countP (fun w => fine (c :: 1 :: w) && decide ((c :: 1 :: w).sum = s)) :=
    flat (fun w => fine (c :: w) && decide ((c :: w).sum = s)) (words m)
  unfold cc kk
  rw [h]
  push_cast <;> ring

theorem kk_eq (m : ℕ) (c d s u : ℤ) (hu : u = s - c) (hcd : c + d ≠ 0) : kk m c d s = cc m d u := by
  have h : (fun w : List ℤ => fine (c :: d :: w) && decide ((c :: d :: w).sum = s))
      = (fun w : List ℤ => fine (d :: w) && decide ((d :: w).sum = u)) := by
    funext w
    have e : ((c :: d :: w).sum = s) ↔ ((d :: w).sum = u) := by
      have q : (c :: d :: w).sum = c + (d :: w).sum := List.sum_cons
      rw [q, hu]
      constructor <;> intro h' <;> linarith
    rw [fine_cons, decide_eq_true hcd, Bool.true_and, decide_eq_decide.mpr e]
  unfold kk cc
  rw [h]

theorem kk_zero (m : ℕ) (c d s : ℤ) (hcd : c + d = 0) : kk m c d s = 0 := by
  have h : (fun w : List ℤ => fine (c :: d :: w) && decide ((c :: d :: w).sum = s)) = (fun _ => false) := by
    funext w
    rw [fine_cons]
    simp [hcd]
  unfold kk
  rw [h]
  simp

theorem cP (m : ℕ) (s u : ℤ) (hu : u = s - 1) : cc (m + 1) 1 s = cc m 0 u + cc m 1 u := by
  rw [cc_succ, kk_zero m 1 (-1) s (by norm_num), kk_eq m 1 0 s u hu (by norm_num), kk_eq m 1 1 s u hu (by norm_num)]
  ring

theorem cZ (m : ℕ) (s : ℤ) : cc (m + 1) 0 s = cc m (-1) s + cc m 1 s := by
  rw [cc_succ, kk_zero m 0 0 s (by norm_num), kk_eq m 0 (-1) s s (by ring) (by norm_num),
    kk_eq m 0 1 s s (by ring) (by norm_num)]
  ring

theorem cM (m : ℕ) (s u : ℤ) (hu : u = s + 1) : cc (m + 1) (-1) s = cc m (-1) u + cc m 0 u := by
  rw [cc_succ, kk_zero m (-1) 1 s (by norm_num), kk_eq m (-1) (-1) s u (by rw [hu]; ring) (by norm_num),
    kk_eq m (-1) 0 s u (by rw [hu]; ring) (by norm_num)]
  ring

theorem cc_base (c s : ℤ) : cc 0 c s = if c = s then 1 else 0 := by
  by_cases h : c = s
  · simp [cc, words, fine_one, h]
  · simp [cc, words, fine_one, h]

theorem rel (m : ℕ) : ∀ s u : ℤ, u = s - 1 → cc m 1 s + cc m (-1) u = cc m 0 s + cc m 0 u := by
  induction m with
  | zero =>
    intro s u hu
    simp only [cc_base]
    split_ifs <;> omega
  | succ m ih =>
    intro s u hu
    have h1 := cP m s u hu
    have h2 := cM m u s (by rw [hu]; ring)
    have h3 := cZ m s
    have h4 := cZ m u
    have h5 := ih s u hu
    linarith

theorem nbr (m : ℕ) (s b c : ℤ) (hb : b = s - 1) (hc : c = s + 1) :
    t (m + 2) s = t (m + 1) b + t (m + 1) s + t (m + 1) c - 2 * t m s := by
  have p1 := cP (m + 1) s b hb
  have z1 := cZ (m + 1) s
  have n1 := cM (m + 1) s c hc
  have p2 := cP m s b hb
  have z2 := cZ m s
  have n2 := cM m s c hc
  have n3 := cM m b s (by rw [hb]; ring)
  have p3 := cP m c s (by rw [hc]; ring)
  have r1 := rel m s b hb
  have r2 := rel m c s (by rw [hc]; ring)
  have q1 := rel (m + 1) s b hb
  have q2 := rel (m + 1) c s (by rw [hc]; ring)
  have zb := cZ m b
  have zc := cZ m c
  unfold t
  show cc (m + 1 + 1) (-1) s + cc (m + 1 + 1) 0 s + cc (m + 1 + 1) 1 s = _
  linarith

theorem t_far (m : ℕ) : ∀ s : ℤ, (s < -((m : ℤ) + 1) ∨ (m : ℤ) + 1 < s) → t m s = 0 := by
  have key : ∀ m : ℕ, ∀ c s : ℤ, (c = -1 ∨ c = 0 ∨ c = 1) → (s < -((m : ℤ) + 1) ∨ (m : ℤ) + 1 < s) → cc m c s = 0 := by
    intro m
    induction m with
    | zero =>
      intro c s hc hs
      rw [cc_base]
      have : c ≠ s := by
        push_cast at hs
        omega
      simp [this]
    | succ m ih =>
      intro c s hc hs
      push_cast at hs
      rcases hc with h | h | h
      · rw [h]
        have e1 := cM m s (s + 1) rfl
        have e2 := ih (-1) (s + 1) (by simp) (by omega)
        have e3 := ih 0 (s + 1) (by simp) (by omega)
        linarith
      · rw [h]
        have e1 := cZ m s
        have e2 := ih (-1) s (by simp) (by omega)
        have e3 := ih 1 s (by simp) (by omega)
        linarith
      · rw [h]
        have e1 := cP m s (s - 1) rfl
        have e2 := ih 0 (s - 1) (by simp) (by omega)
        have e3 := ih 1 (s - 1) (by simp) (by omega)
        linarith
  intro s hs
  have e1 := key m (-1) s (by simp) hs
  have e2 := key m 0 s (by simp) hs
  have e3 := key m 1 s (by simp) hs
  unfold t
  linarith

theorem t0_m1 : t 0 (-1) = 1 := by simp [t, cc_base]
theorem t0_p0 : t 0 (0) = 1 := by simp [t, cc_base]
theorem t0_p1 : t 0 (1) = 1 := by simp [t, cc_base]

theorem t1_m2 : t 1 (-2) = 1 := by
  have h1 := cP 0 (-2) (-3) (by norm_num)
  have h2 := cZ 0 (-2)
  have h3 := cM 0 (-2) (-1) (by norm_num)
  simp only [cc_base] at h1 h2 h3
  norm_num at h1 h2 h3
  unfold t
  linarith

theorem t1_m1 : t 1 (-1) = 2 := by
  have h1 := cP 0 (-1) (-2) (by norm_num)
  have h2 := cZ 0 (-1)
  have h3 := cM 0 (-1) (0) (by norm_num)
  simp only [cc_base] at h1 h2 h3
  norm_num at h1 h2 h3
  unfold t
  linarith

theorem t1_p0 : t 1 (0) = 0 := by
  have h1 := cP 0 (0) (-1) (by norm_num)
  have h2 := cZ 0 (0)
  have h3 := cM 0 (0) (1) (by norm_num)
  simp only [cc_base] at h1 h2 h3
  norm_num at h1 h2 h3
  unfold t
  linarith

theorem t1_p1 : t 1 (1) = 2 := by
  have h1 := cP 0 (1) (0) (by norm_num)
  have h2 := cZ 0 (1)
  have h3 := cM 0 (1) (2) (by norm_num)
  simp only [cc_base] at h1 h2 h3
  norm_num at h1 h2 h3
  unfold t
  linarith

theorem t1_p2 : t 1 (2) = 1 := by
  have h1 := cP 0 (2) (1) (by norm_num)
  have h2 := cZ 0 (2)
  have h3 := cM 0 (2) (3) (by norm_num)
  simp only [cc_base] at h1 h2 h3
  norm_num at h1 h2 h3
  unfold t
  linarith


theorem two (m : ℕ) :
  (∀ s a b c d : ℤ, a = s - 2 → b = s - 1 → c = s + 1 → d = s + 2 →
    (2 * (m : ℤ) + 8) * t m b + (1 * (m : ℤ) + 5) * t m s + (-2 * (m : ℤ) + 1) * t m c + (-1 * (m : ℤ) + 1) * t m d + (-1 * (m : ℤ) - 4) * t (m + 1) a + (-2 * (m : ℤ) - 7) * t (m + 1) b + (1 * (m : ℤ) + 0) * t (m + 1) s + (2 * (m : ℤ) + 2) * t (m + 1) c
      = s * ((2) * t m b + (5) * t m s + (-3) * t m c + (-1) * t m d + (-1) * t (m + 1) a + (-3) * t (m + 1) b + (1) * t (m + 1) s))
  ∧
  (∀ s a b c d : ℤ, a = s - 2 → b = s - 1 → c = s + 1 → d = s + 2 →
    (-1 * (m : ℤ) + 1) * t m a + (-3 * (m : ℤ) - 7) * t m b + (-1 * (m : ℤ) - 5) * t m s + (3 * (m : ℤ) - 2) * t m c + (2 * (m : ℤ) - 2) * t m d + (1 * (m : ℤ) + 4) * t (m + 1) a + (5 * (m : ℤ) + 12) * t (m + 1) b + (-1 * (m : ℤ) + 0) * t (m + 1) s + (-5 * (m : ℤ) - 7) * t (m + 1) c
      = s * ((1) * t m a + (-14) * t m s + (5) * t m c + (2) * t m d + (1) * t (m + 1) a + (4) * t (m + 1) b + (1) * t (m + 1) c)) := by
  induction m with
  | zero =>
    have far0 := t_far 0
    have far1 := t_far 1
    push_cast at far0 far1
    constructor
    · intro s a b c d ha hb hc hd
      subst ha hb hc hd
      by_cases h1 : s < -4
      · simp [far0 (s - 2) (by omega), far1 (s - 2) (by omega), far0 (s - 1) (by omega), far1 (s - 1) (by omega), far0 s (by omega), far1 s (by omega), far0 (s + 1) (by omega), far1 (s + 1) (by omega), far0 (s + 2) (by omega), far1 (s + 2) (by omega)]
      · by_cases h2 : 4 < s
        · simp [far0 (s - 2) (by omega), far1 (s - 2) (by omega), far0 (s - 1) (by omega), far1 (s - 1) (by omega), far0 s (by omega), far1 s (by omega), far0 (s + 1) (by omega), far1 (s + 1) (by omega), far0 (s + 2) (by omega), far1 (s + 2) (by omega)]
        · have h3 : -4 ≤ s := by omega
          have h4 : s ≤ 4 := by omega
          interval_cases s <;> norm_num [t0_m1, t0_p0, t0_p1, t1_m2, t1_m1, t1_p0, t1_p1, t1_p2, far0 (-6) (by norm_num), far0 (-5) (by norm_num), far0 (-4) (by norm_num), far0 (-3) (by norm_num), far0 (-2) (by norm_num), far0 (2) (by norm_num), far0 (3) (by norm_num), far0 (4) (by norm_num), far0 (5) (by norm_num), far0 (6) (by norm_num), far1 (-6) (by norm_num), far1 (-5) (by norm_num), far1 (-4) (by norm_num), far1 (-3) (by norm_num), far1 (3) (by norm_num), far1 (4) (by norm_num), far1 (5) (by norm_num), far1 (6) (by norm_num)]
    · intro s a b c d ha hb hc hd
      subst ha hb hc hd
      by_cases h1 : s < -4
      · simp [far0 (s - 2) (by omega), far1 (s - 2) (by omega), far0 (s - 1) (by omega), far1 (s - 1) (by omega), far0 s (by omega), far1 s (by omega), far0 (s + 1) (by omega), far1 (s + 1) (by omega), far0 (s + 2) (by omega), far1 (s + 2) (by omega)]
      · by_cases h2 : 4 < s
        · simp [far0 (s - 2) (by omega), far1 (s - 2) (by omega), far0 (s - 1) (by omega), far1 (s - 1) (by omega), far0 s (by omega), far1 s (by omega), far0 (s + 1) (by omega), far1 (s + 1) (by omega), far0 (s + 2) (by omega), far1 (s + 2) (by omega)]
        · have h3 : -4 ≤ s := by omega
          have h4 : s ≤ 4 := by omega
          interval_cases s <;> norm_num [t0_m1, t0_p0, t0_p1, t1_m2, t1_m1, t1_p0, t1_p1, t1_p2, far0 (-6) (by norm_num), far0 (-5) (by norm_num), far0 (-4) (by norm_num), far0 (-3) (by norm_num), far0 (-2) (by norm_num), far0 (2) (by norm_num), far0 (3) (by norm_num), far0 (4) (by norm_num), far0 (5) (by norm_num), far0 (6) (by norm_num), far1 (-6) (by norm_num), far1 (-5) (by norm_num), far1 (-4) (by norm_num), far1 (-3) (by norm_num), far1 (3) (by norm_num), far1 (4) (by norm_num), far1 (5) (by norm_num), far1 (6) (by norm_num)]
  | succ m ih =>
    obtain ⟨i0, i1⟩ := ih
    constructor
    · intro s a b c d ha hb hc hd
      subst ha hb hc hd
      have n0 := nbr m (s - 2) (s - 3) (s - 1) (by ring) (by ring)
      have n1 := nbr m (s - 1) (s - 2) s (by ring) (by ring)
      have n2 := nbr m s (s - 1) (s + 1) (by ring) (by ring)
      have n3 := nbr m (s + 1) s (s + 2) (by ring) (by ring)
      have e0 := i0 (s - 1) (s - 3) (s - 2) s (s + 1) (by ring) (by ring) (by ring) (by ring)
      have e1 := i0 s (s - 2) (s - 1) (s + 1) (s + 2) (by ring) (by ring) (by ring) (by ring)
      have e2 := i0 (s + 1) (s - 1) s (s + 2) (s + 3) (by ring) (by ring) (by ring) (by ring)
      have e3 := i1 (s + 1) (s - 1) s (s + 2) (s + 3) (by ring) (by ring) (by ring) (by ring)
      push_cast
      try simp only [Nat.add_assoc, Nat.reduceAdd]
      linear_combination ((-1) * ((m : ℤ) + 1) + (-4) - s * (-1)) * n0 + ((-2) * ((m : ℤ) + 1) + (-7) - s * (-3)) * n1 + ((1) * ((m : ℤ) + 1) + (0) - s * (1)) * n2 + ((2) * ((m : ℤ) + 1) + (2) - s * (0)) * n3 + (1) * e0 + (1) * e1 + (-2) * e2 + (-1) * e3
    · intro s a b c d ha hb hc hd
      subst ha hb hc hd
      have n0 := nbr m (s - 2) (s - 3) (s - 1) (by ring) (by ring)
      have n1 := nbr m (s - 1) (s - 2) s (by ring) (by ring)
      have n2 := nbr m s (s - 1) (s + 1) (by ring) (by ring)
      have n3 := nbr m (s + 1) s (s + 2) (by ring) (by ring)
      have e0 := i0 (s - 1) (s - 3) (s - 2) s (s + 1) (by ring) (by ring) (by ring) (by ring)
      have e1 := i0 s (s - 2) (s - 1) (s + 1) (s + 2) (by ring) (by ring) (by ring) (by ring)
      have e2 := i0 (s + 1) (s - 1) s (s + 2) (s + 3) (by ring) (by ring) (by ring) (by ring)
      have e3 := i1 (s + 1) (s - 1) s (s + 2) (s + 3) (by ring) (by ring) (by ring) (by ring)
      push_cast
      try simp only [Nat.add_assoc, Nat.reduceAdd]
      linear_combination ((1) * ((m : ℤ) + 1) + (4) - s * (1)) * n0 + ((5) * ((m : ℤ) + 1) + (12) - s * (4)) * n1 + ((-1) * ((m : ℤ) + 1) + (0) - s * (0)) * n2 + ((-5) * ((m : ℤ) + 1) + (-7) - s * (1)) * n3 + (-1) * e0 + (-3) * e1 + (6) * e2 + (3) * e3

theorem baby_A199825 (m : ℕ) : (((((((((m : ℤ) + 6) + 2) * babyseq (m + 5)) - ((((m : ℤ) + 6) + 2) * babyseq (m + 4))) - ((((m : ℤ) + 6) - 2) * babyseq (m + 3))) - (((3 * ((m : ℤ) + 6)) + 4) * babyseq (m + 2))) + (2 * babyseq (m + 1))) + (((4 * ((m : ℤ) + 6)) - 12) * babyseq m)) = 0 := by
  have h : ∀ i : ℕ, babyseq i = t (i + 2) 0 := by
    intro i
    have q := flat (fun w => fine w && decide (w.sum = 0)) (words (i + 2))
    have q' : babyseq i = (((words (i + 2)).countP (fun w => fine ((-1) :: w) && decide (((-1) :: w).sum = 0))
        + (words (i + 2)).countP (fun w => fine (0 :: w) && decide ((0 :: w).sum = 0))
        + (words (i + 2)).countP (fun w => fine (1 :: w) && decide ((1 :: w).sum = 0)) : ℕ) : ℤ) := by
      unfold babyseq
      exact congrArg (fun k : ℕ => (k : ℤ)) q
    rw [q']
    unfold t cc
    push_cast <;> ring
  obtain ⟨i0, i1⟩ := two (m + 2)
  have g5_5 := nbr (m + 5) 0 (-1) 1 (by norm_num) (by norm_num)
  have g4_4 := nbr (m + 4) (-1) (-2) 0 (by norm_num) (by norm_num)
  have g4_6 := nbr (m + 4) 1 0 2 (by norm_num) (by norm_num)
  have g3_3 := nbr (m + 3) (-2) (-3) (-1) (by norm_num) (by norm_num)
  have g3_4 := nbr (m + 3) (-1) (-2) 0 (by norm_num) (by norm_num)
  have g3_5 := nbr (m + 3) 0 (-1) 1 (by norm_num) (by norm_num)
  have g3_6 := nbr (m + 3) 1 0 2 (by norm_num) (by norm_num)
  have g3_7 := nbr (m + 3) 2 1 3 (by norm_num) (by norm_num)
  have g2_2 := nbr (m + 2) (-3) (-4) (-2) (by norm_num) (by norm_num)
  have g2_3 := nbr (m + 2) (-2) (-3) (-1) (by norm_num) (by norm_num)
  have g2_4 := nbr (m + 2) (-1) (-2) 0 (by norm_num) (by norm_num)
  have g2_5 := nbr (m + 2) 0 (-1) 1 (by norm_num) (by norm_num)
  have g2_6 := nbr (m + 2) 1 0 2 (by norm_num) (by norm_num)
  have g2_7 := nbr (m + 2) 2 1 3 (by norm_num) (by norm_num)
  have g2_8 := nbr (m + 2) 3 2 4 (by norm_num) (by norm_num)
  have f0 := i0 (-2) (-4) (-3) (-1) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f1 := i0 (-1) (-3) (-2) 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f2 := i0 0 (-2) (-1) 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f3 := i0 1 (-1) 0 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f4 := i0 2 0 1 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f5 := i0 3 1 2 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f6 := i1 0 (-2) (-1) 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f7 := i1 2 0 1 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f8 := i1 3 1 2 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h (m + 5), h (m + 4), h (m + 3), h (m + 2), h (m + 1), h m]
  push_cast at *
  try simp only [Nat.add_assoc, Nat.reduceAdd] at *
  linear_combination ((m : ℤ) + 8) * g5_5 + ((m : ℤ) + 8) * g4_4 + ((m : ℤ) + 8) * g4_6 + ((m : ℤ) + 8) * g3_3 + ((m : ℤ) + 8) * g3_4 + (-(m : ℤ) - 4) * g3_5 + ((m : ℤ) + 8) * g3_6 + ((m : ℤ) + 8) * g3_7 + ((m : ℤ) + 8) * g2_2 + (2*(m : ℤ) + 16) * g2_3 + (-(m : ℤ) - 4) * g2_4 + (-2*(m : ℤ) - 10) * g2_5 + (-(m : ℤ) - 4) * g2_6 + (2*(m : ℤ) + 16) * g2_7 + ((m : ℤ) + 8) * g2_8 + (-1) * f0 + (-1) * f1 + (2) * f2 + (1) * f3 + (-3) * f4 + (-2) * f5 + (1) * f6 + (-2) * f7 + (-1) * f8

#print axioms baby_A199825
