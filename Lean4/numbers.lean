import Mathlib

def evenSum : Nat → Nat
  | 0 => 0
  | n + 1 => evenSum n + 2 * (n + 1)

theorem even_sum_is_even (n : Nat) :
  ∃ k, evenSum n = 2 * k := by
  induction n with
    | zero =>
      use 0
      rfl
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      simp [evenSum]
      rw [hk]
      use k + n + 1
      ring

def sumNat : Nat → Nat
  | 0 => 0
  | n + 1 => sumNat n + (n + 1)

theorem sum_nat_formula (n : Nat) :
    2 * sumNat n = n * (n + 1) := by
  induction n with
    | zero => rfl
    | succ n ih =>
      simp only [sumNat, mul_add]
      rw [ih]
      ring

def oddSum : Nat → Nat
  | 0 => 0
  | n + 1 => oddSum n + (2 * n + 1)

theorem odd_sum_formula (n : Nat) :
    oddSum n = n * n := by
  induction n with
    | zero => rfl
    | succ n ih =>
      simp only [oddSum]
      rw [ih]
      ring

theorem even_square (n : Int) :
    ∃ k : Int, (2 * n) ^ 2 = 2 * k := by
  use 2 * n ^ 2
  ring

theorem even_add_even (a b : Int)
    (ha : ∃ k, a = 2 * k)
    (hb : ∃ k, b = 2 * k) :
    ∃ k, a + b = 2 * k := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  use a + b
  rw [ha, hb]
  ring

theorem odd_square (n : Int)
    (h : ∃ k : Int, n = 2 * k + 1) :
    ∃ k : Int, n ^ 2 = 2 * k + 1 := by
  obtain ⟨ka, ha⟩ := h
  rw [ha]
  use 2 * ka ^ 2 + 2 * ka
  ring

theorem nat_nonnegative (n : Nat) :
    0 ≤ n := by
  exact Nat.zero_le n

theorem consecutive_product_even (n : Int) :
    ∃ k : Int, n * (n + 1) = 2 * k := by
  have h := Int.even_or_odd n
  cases h with
  | inl he =>
    obtain ⟨ka, ha⟩ := he
    rw [ha]
    use 2*ka^2 + ka
    ring
  | inr ho =>
    obtain ⟨ka, ha⟩ := ho
    rw [ha]
    use 2*ka^2 + 3*ka + 1
    ring

theorem three_consecutive_sum (n : Int) :
    n + (n + 1) + (n + 2) = 3 * (n + 1) := by
  ring

def sumSquares : Nat → Nat
  | 0 => 0
  | n + 1 => sumSquares n + (n + 1) ^ 2

theorem sum_squares_formula (n : Nat) :
    6 * sumSquares n = n * (n + 1) * (2 * n + 1) := by
  induction n with
    | zero => rfl
    | succ n hi =>
      simp only [sumSquares, mul_add]
      rw [hi]
      ring

theorem three_dvd_add (a b : Int)
    (ha : ∃ k : Int, a = 3 * k)
    (hb : ∃ k : Int, b = 3 * k) :
    ∃ k : Int, a + b = 3 * k := by
    obtain ⟨ka, ha⟩ := ha
    obtain ⟨kb, hb⟩ := hb
    rw [ha, hb]
    use ka + kb
    ring

theorem three_dvd_mul (a b : Int)
    (ha : ∃ k : Int, a = 3 * k)
    (hb : ∃ k : Int, b = 3 * k) :
    ∃ k : Int, a * b = 3 * k := by
    obtain ⟨ka, ha⟩ := ha
    obtain ⟨kb, hb⟩ := hb
    rw [ha, hb]
    use 3 * ka * kb
    ring

theorem three_dvd_sub (a b : Int)
    (ha : ∃ k : Int, a = 3 * k)
    (hb : ∃ k : Int, b = 3 * k) :
    ∃ k : Int, a - b = 3 * k := by
  obtain ⟨ka, ha⟩ := ha
  obtain ⟨kb, hb⟩ := hb
  rw [ha, hb]
  use ka - kb
  ring

theorem odd_add_odd (a b : Int)
    (ha : ∃ k : Int, a = 2 * k + 1)
    (hb : ∃ k : Int, b = 2 * k + 1) :
    ∃ k : Int, a + b = 2 * k := by
  obtain ⟨ka, ha⟩ := ha
  obtain ⟨kb, hb⟩ := hb
  rw [ha, hb]
  use ka + kb + 1
  ring

theorem even_add_even' (a b : Int)
    (ha : ∃ k : Int, a = 2 * k)
    (hb : ∃ k : Int, b = 2 * k) :
    ∃ k : Int, a + b = 2 * k := by
  by_contra h
  obtain ⟨ka, ha⟩ := ha
  obtain ⟨kb, hb⟩ := hb
  apply h
  use ka + kb
  omega

theorem odd_add_odd' (a b : Int)
    (ha : ∃ k : Int, a = 2 * k + 1)
    (hb : ∃ k : Int, b = 2 * k + 1) :
    ∃ k : Int, a + b = 2 * k := by
  by_contra h
  obtain ⟨ka, ha⟩ := ha
  obtain ⟨kb, hb⟩ := hb
  apply h
  use ka + kb + 1
  omega

theorem odd_mul_odd (a b : Int)
    (ha : ∃ k : Int, a = 2 * k + 1)
    (hb : ∃ k : Int, b = 2 * k + 1) :
    ∃ k : Int, a * b = 2 * k + 1 := by
  by_contra h
  obtain ⟨ka, ha⟩ := ha
  obtain ⟨kb, hb⟩ := hb
  apply h
  rw [ha, hb]
  use ka + 2*ka*kb + kb
  ring

theorem even_mul_any (a b : Int)
    (ha : ∃ k : Int, a = 2 * k) :
    ∃ k : Int, a * b = 2 * k := by
  by_contra h
  obtain ⟨ka, ha⟩ := ha
  apply h
  rw [ha]
  use ka * b
  ring

theorem even_sub_even (a b : Int)
    (ha : ∃ k : Int, a = 2 * k)
    (hb : ∃ k : Int, b = 2 * k) :
    ∃ k : Int, a - b = 2 * k := by
  by_contra h
  obtain ⟨ka, ha⟩ := ha
  obtain ⟨kb, hb⟩ := hb
  apply h
  rw [ha, hb]
  use ka - kb
  ring

theorem odd_mul_implies_odd (a b : Int)
    (h : ∃ k : Int, a * b = 2 * k + 1) :
    ∃ k : Int, a = 2 * k + 1 := by
  by_contra hn
  have hparity := Int.even_or_odd a
  cases hparity with
  | inl he =>
    obtain ⟨k, hk⟩ := he
    obtain ⟨m, hm⟩ := h
    rw [hk] at hm
    have hm' : 2 * (k * b) = 2 * m + 1 := by
      calc
        2 * (k * b) = (k + k) * b := by ring
        _ = 2 * m + 1 := hm
    omega
  | inr ho =>
    obtain ⟨k, hk⟩ := ho
    apply hn
    use k

theorem even_mul_any_contra' (a b : Int) :
    (∃ k : Int, a = 2 * k) →
    (∃ k : Int, a * b = 2 * k) := by
  contrapose!
  intro hprod
  intro k
  intro ha
  have h := hprod (k * b)
  rw [ha] at h
  apply h
  ring

theorem even_mul_any_contra'' (a b : Int) :
    Even a → Even (a * b) := by
  contrapose!
  intro hab
  have hparity := Int.even_or_odd a
  cases hparity with
  | inl he =>
    obtain ⟨k, hk⟩ := he
    obtain ⟨m, hm⟩ := hab
    rw [hk] at hm
    have h : 2 * (k * b) = 2 * m + 1 := by
      calc
        2 * (k * b) = (k + k) * b := by ring
        _ = 2 * m + 1 := hm
    omega
  | inr ho =>
    exact ho

theorem mul_ne_zero_implies_ne_zero (a b : Int) :
    a * b ≠ 0 → a ≠ 0 := by
  contrapose
  intro ha
  rw [ha]
  ring

theorem add_ne_zero_implies_ne_zero_or_ne_zero (a b : Int) :
    a + b ≠ 0 → a ≠ 0 ∨ b ≠ 0 := by
  contrapose!
  intro ha
  obtain ⟨a', b'⟩ := ha
  rw [a', b']
  ring

theorem sub_ne_zero_implies_ne_zero_or_ne_zero (a b : Int) :
    a - b ≠ 0 → a ≠ b := by
  contrapose
  intro ha
  obtain ⟨a', b'⟩ := ha
  ring

theorem even_add_even'' (a b : Int)
    (ha : Even a)
    (hb : Even b) :
    Even (a + b) := by
  obtain ⟨ka, hka⟩ := ha
  obtain ⟨kb, hkb⟩ := hb
  rw [hka, hkb]
  use ka + kb
  ring

theorem dvd_add' (a b c : Int)
    (hab : a ∣ b)
    (hac : a ∣ c) :
    a ∣ b + c := by
  obtain ⟨kb, hkb⟩ := hab
  obtain ⟨kc, hkc⟩ := hac
  use kb + kc
  rw [hkb, hkc]
  ring

theorem dvd_mul_right' (a b c : Int)
    (h : a ∣ b) :
    a ∣ b * c := by
  obtain ⟨k, hk⟩ := h
  rw [hk]
  use k * c
  ring

theorem dvd_trans' (a b c : Int)
    (hab : a ∣ b)
    (hbc : b ∣ c) :
    a ∣ c := by
  obtain ⟨kab, hkab⟩ := hab
  obtain ⟨kbc, hkbc⟩ := hbc
  use kab * kbc
  rw [hkbc, hkab]
  ring

theorem dvd_add_three (a b c d : Int)
    (hab : a ∣ b)
    (hac : a ∣ c)
    (had : a ∣ d) :
    a ∣ b + c + d := by
  have hbc : a ∣ b + c := dvd_add' a b c hab hac
  have hcd : a ∣ (b + c) + d := dvd_add' a (b + c) d hbc had
  exact hcd

theorem dvd_linear_combination (a b c : Int)
    (hab : a ∣ b)
    (hac : a ∣ c) :
    a ∣ 3 * b + 2 * c := by
  have h3b : a ∣ b * 3 := dvd_mul_right' a b 3 hab
  have h2c : a ∣ c * 2 := dvd_mul_right' a c 2 hac
  have hsum : a ∣ b * 3 + c * 2 := dvd_add' a (b * 3) (c * 2) h3b h2c
  simpa [mul_comm] using hsum

theorem dvd_mul_left' (a b c : Int)
    (h : a ∣ b) :
    a ∣ c * b := by
  have hml : a ∣ b * c := dvd_mul_right' a b c h
  simpa [mul_comm] using hml

theorem dvd_sub' (a b c : Int)
    (hab : a ∣ b)
    (hac : a ∣ c) :
    a ∣ b - c := by
  have h' : a ∣ -1 * c := dvd_mul_left' a c (-1) hac
  have h'' : a ∣ b + (-1 * c) := dvd_add' a b (-1 * c) hab h'
  simpa [sub_eq_add_neg, mul_comm] using h''

theorem dvd_add_twice (a b c : Int)
    (hab : a ∣ b)
    (hac : a ∣ c) :
    a ∣ b + 2 * c := by
  have h' : a ∣ 2 * c := dvd_mul_left' a c 2 hac
  have h'' : a ∣ b + (2 * c) := dvd_add' a b (2 * c) hab h'
  exact h''

theorem gcd_dvd_both (a b : ℕ) :
    Nat.gcd a b ∣ a ∧ Nat.gcd a b ∣ b := by
  constructor
  case left =>
    exact Nat.gcd_dvd_left a b
  case right =>
    exact Nat.gcd_dvd_right a b
