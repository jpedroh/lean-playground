import Lean4.Geometry.Vec3
import Lean4.Geometry.DotProduct
import Lean4.Geometry.Smul

def Vec3.crossProduct (u v : Vec3) : Vec3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

theorem crossProduct_self (u : Vec3) : u.crossProduct u = Vec3.zero := by
  unfold Vec3.crossProduct Vec3.zero
  ring

theorem crossProduct_self_neg (u : Vec3) : u.crossProduct u.neg = Vec3.zero := by
  unfold Vec3.crossProduct Vec3.zero Vec3.neg
  ring

theorem crossProduct_antisymm (u v : Vec3)
    : Vec3.crossProduct u v = Vec3.neg (Vec3.crossProduct v u) := by
  unfold Vec3.crossProduct Vec3.neg
  ring

theorem crossProduct_dist_left (u v w : Vec3)
    : Vec3.crossProduct (u.add v) (w) = (u.crossProduct w).add (v.crossProduct w) := by
  unfold Vec3.crossProduct Vec3.add
  ring

theorem crossProduct_dist_right (u v w : Vec3)
    : Vec3.crossProduct u (v.add w) = (u.crossProduct v).add (u.crossProduct w) := by
  unfold Vec3.crossProduct Vec3.add
  ring

theorem crossProduct_dist_left_sub (u v w : Vec3)
    : Vec3.crossProduct (u.sub v) (w) = (u.crossProduct w).sub (v.crossProduct w) := by
  unfold Vec3.crossProduct Vec3.sub Vec3.add Vec3.neg
  ring

theorem crossProduct_dist_right_sub (u v w : Vec3)
    : Vec3.crossProduct u (v.sub w) = (u.crossProduct v).sub (u.crossProduct w) := by
  unfold Vec3.crossProduct Vec3.sub Vec3.add Vec3.neg
  ring

theorem crossProduct_smul_left (m : ℝ) (u v : Vec3)
    : Vec3.crossProduct (u.smul m) v = Vec3.smul m (u.crossProduct v) := by
  unfold Vec3.crossProduct Vec3.smul
  ring

lemma crossProduct_withZeroEqualsZero (u : Vec3)
    : Vec3.crossProduct Vec3.zero u = Vec3.zero := by
  unfold Vec3.crossProduct Vec3.zero
  simp

lemma crossProduct_withZeroEqualsZeroRight (u : Vec3)
    : Vec3.crossProduct u Vec3.zero = Vec3.zero := by
  unfold Vec3.crossProduct Vec3.zero
  simp

lemma crossProduct_betweenCollinearsEqualsZero (u v : Vec3) (h : Vec3.Collinear u v)
    : Vec3.crossProduct u v = Vec3.zero := by
  unfold Vec3.crossProduct Vec3.zero
  unfold Vec3.Collinear Vec3.smul at h
  obtain ⟨m, hm⟩ := h
  rw [hm]
  ring

theorem crossProduct_eq_zero_iff (u v : Vec3)
    : u = Vec3.zero ∨ v = Vec3.zero ∨ Vec3.Collinear u v
      ↔ Vec3.crossProduct u v = Vec3.zero := by
  constructor
  · intro h
    rcases h with hu | hv | h
    · rw [hu]
      exact crossProduct_withZeroEqualsZero v
    · rw [hv]
      exact crossProduct_withZeroEqualsZeroRight u
    · exact crossProduct_betweenCollinearsEqualsZero u v h
  · sorry -- Essa prova é um porre

theorem crossProduct_orthogonal (u v : Vec3)
    : Vec3.IsOrthogonal (Vec3.crossProduct u v) v
      ∧ Vec3.IsOrthogonal (Vec3.crossProduct u v) u := by
  constructor
  · unfold Vec3.crossProduct Vec3.IsOrthogonal Vec3.dot
    ring
  · unfold Vec3.crossProduct Vec3.IsOrthogonal Vec3.dot
    ring

theorem crossProduct_normSq (u v : Vec3)
    : Vec3.normSq (Vec3.crossProduct u v)
      = Vec3.normSq u * Vec3.normSq v - (Vec3.dot u v) ^ 2 := by
  unfold Vec3.crossProduct Vec3.normSq Vec3.dot
  ring

theorem Vec3.crossProduct_triple (u v w : Vec3)
    : Vec3.crossProduct u (Vec3.crossProduct v w)
      = Vec3.sub (Vec3.smul (Vec3.dot u w) v) (Vec3.smul (Vec3.dot u v) w) := by
  unfold Vec3.crossProduct Vec3.smul Vec3.dot Vec3.sub Vec3.add Vec3.neg
  ring

lemma Vec3.smul_negative (k : ℝ) (u : Vec3) : (Vec3.smul k u).neg = Vec3.smul (-k) u := by
  unfold Vec3.smul Vec3.neg
  ring

theorem Vec3.crossProduct_jacobi (u v w : Vec3)
    : Vec3.add
        (Vec3.add
          (Vec3.crossProduct u (Vec3.crossProduct v w))
          (Vec3.crossProduct v (Vec3.crossProduct w u)))
        (Vec3.crossProduct w (Vec3.crossProduct u v))
      = Vec3.zero := by
  simp [Vec3.crossProduct_triple, Vec3.sub, Vec3.dotProduct_comm, Vec3.add_comm,
    Vec3.smul_negative]
  unfold Vec3.add Vec3.dot Vec3.smul Vec3.zero
  ring
