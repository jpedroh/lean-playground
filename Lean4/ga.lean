import Mathlib

def vec (X Y : ℝ × ℝ) : ℝ × ℝ :=
  (Y.1 - X.1, Y.2 - X.2)

def IsMidpoint (A M B : ℝ × ℝ) : Prop :=
  vec A M = vec M B

theorem midpoint_average (A B : ℝ × ℝ)
  : IsMidpoint A ((A.1 + B.1) / 2, (A.2 + B.2) / 2) B:= by
  unfold IsMidpoint vec
  apply Prod.ext
  case fst => ring
  case snd => ring

def distSq (A B : ℝ × ℝ) : ℝ :=
  (B.1 - A.1)^2 + (B.2 - A.2)^2

theorem distSq_comm (A B : ℝ × ℝ) :
  distSq A B = distSq B A := by
  unfold distSq
  ring

def normSq (u : ℝ × ℝ) : ℝ :=
  distSq (0, 0) u

theorem parallelogram_identity (u v : ℝ × ℝ) :
    normSq (u.1 + v.1, u.2 + v.2)
    + normSq (u.1 - v.1, u.2 - v.2)
    =
    2 * normSq u + 2 * normSq v := by
  unfold normSq
  unfold distSq
  ring

def dot (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2 * v.2

theorem cosine_law (u v : ℝ × ℝ) :
    normSq (u.1 - v.1, u.2 - v.2) =
    normSq u + normSq v - 2 * dot u v := by
  unfold normSq
  unfold distSq
  unfold dot
  ring

theorem dot_comm (u v : ℝ × ℝ) :
  dot u v = dot v u := by
  unfold dot
  ring

theorem pythagorean (a b : ℝ) :
    distSq (0, 0) (a, 0) +
    distSq (0, 0) (0, b) =
    distSq (a, 0) (0, b) := by
  unfold distSq
  ring

theorem dot_axes_zero (a b : ℝ) :
    dot (a, 0) (0, b) = 0 := by
    unfold dot
    ring

theorem pythagorean' (a b : ℝ) :
    distSq (0, 0) (a, 0) +
    distSq (0, 0) (0, b) =
    distSq (a, 0) (0, b) := by
  have h' := cosine_law (a, 0) (0, b)
  rw [dot_axes_zero] at h'
  unfold normSq at h'
  simp [distSq]

def IsOrthogonal (u v : ℝ × ℝ) : Prop :=
  dot u v = 0

theorem orthogonal_normSq (u v : ℝ × ℝ)
    (h : IsOrthogonal u v) :
    normSq (u.1 + v.1, u.2 + v.2) =
    normSq u + normSq v := by
  unfold IsOrthogonal dot at h
  unfold normSq
  unfold distSq
  simp
  ring
  linear_combination 2 * h

theorem sum_vec_comm (u v : ℝ × ℝ) :
  (u.1 + v.1, u.2 + v.2) = (v.1 + u.1, v.2 + u.2) := by
    ring

