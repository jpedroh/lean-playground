import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

structure Vec3 where
  x : ℝ
  y : ℝ
  z : ℝ

def Vec3.zero : Vec3 := ⟨0, 0, 0⟩

def Vec3.dot (u v : Vec3) : ℝ :=
  u.x * v.x + u.y * v.y + u.z * v.z

def Vec3.add (u v : Vec3) : Vec3 :=
  ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

def Vec3.sub (u v : Vec3) : Vec3 :=
  ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩

def Vec3.smul (m : ℝ) (u : Vec3) : Vec3 :=
  ⟨m * u.x, m * u.y, m * u.z⟩

def Vec3.normSq (u : Vec3) : ℝ :=
  u.dot u

noncomputable def Vec3.norm (u : Vec3) : ℝ :=
  Real.sqrt (Vec3.normSq u)

noncomputable def Vec3.cosAngle (u v : Vec3)
    (hu : u ≠ Vec3.zero) (hv : v ≠ Vec3.zero) : ℝ :=
  Vec3.dot u v / (Vec3.norm u * Vec3.norm v)

noncomputable def Vec3.projection (u v : Vec3) : Vec3 :=
  Vec3.smul (u.dot v / v.normSq) v

def Vec3.neg (u : Vec3) : Vec3 :=
  ⟨-u.x, -u.y, -u.z⟩

def Vec3.Collinear (u v : Vec3) : Prop :=
  ∃ m : ℝ, u = Vec3.smul m v

def Vec3.IsOrthogonal (u v : Vec3) : Prop :=
  Vec3.dot u v = 0

noncomputable def Vec3.angle (u v : Vec3)
    (hu : u ≠ Vec3.zero) (hv : v ≠ Vec3.zero) : ℝ :=
  Real.arccos (Vec3.cosAngle u v hu hv)

def Vec3.IsCoplanar (u v w : Vec3) : Prop :=
  ∃ n : Vec3,
    n ≠ Vec3.zero ∧
    dot n u = 0 ∧
    dot n v = 0 ∧
    dot n w = 0

def Vec3.IsParallel (u v : Vec3) : Prop :=
  ∃ k : ℝ, u = v.smul k

@[ext]
theorem Vec3.ext (u v : Vec3)
    (hx : u.x = v.x)
    (hy : u.y = v.y)
    (hz : u.z = v.z) :
    u = v := by
  cases u
  cases v
  simp_all
