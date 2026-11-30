import Mathlib.Tactic.Group

namespace FreeGroupCenterpoles

variable {G : Type*} [Group G]

def reflection (c x : G) : G := c * x⁻¹ * c

def twoReflections (c x : G) : G := reflection c (reflection 1 x)

def rightMacro (a b x : G) : G :=
  twoReflections a (twoReflections b (reflection 1 (reflection (a * b) x)))

def inverseTwoReflections (c x : G) : G := reflection 1 (reflection c x)

def inverseRightMacro (a b x : G) : G :=
  reflection (a * b) (reflection 1 (inverseTwoReflections b (inverseTwoReflections a x)))

def leftMacro (a b x : G) : G :=
  reflection 1 (inverseRightMacro a b (reflection 1 x))

def bufferMacro (a b x : G) : G :=
  twoReflections a (leftMacro a b (reflection 1 (reflection a x)))

theorem reflect_twice (c x : G) : reflection c (reflection c x) = x := by
  unfold reflection
  group

theorem left_translate_reflection (g c x : G) :
    reflection (g * c) (g * x) = g * reflection c x := by
  unfold reflection
  group

theorem right_macro (a b x : G) :
    rightMacro a b x = x * (b⁻¹ * a⁻¹ * b * a) := by
  unfold rightMacro twoReflections reflection
  group

theorem left_macro (a b x : G) :
    leftMacro a b x = (b⁻¹ * a⁻¹ * b * a) * x := by
  unfold leftMacro inverseRightMacro inverseTwoReflections reflection
  group

theorem buffer_macro (a b x : G) :
    bufferMacro a b x = (a * (b⁻¹ * a⁻¹ * b * a) * a⁻¹) * x := by
  unfold bufferMacro
  rw [left_macro]
  unfold twoReflections reflection
  group

theorem odd_fixed_point_square {w p x : G}
    (fixes : x = w * x⁻¹ * p⁻¹) : (x * p) * (x * p) = w * p := by
  calc
    (x * p) * (x * p) = (w * x⁻¹ * p⁻¹ * p) * (x * p) :=
      congrArg (fun y => (y * p) * (x * p)) fixes
    _ = w * p := by group

theorem fixed_point_from_axis {w v x z p q : G}
    (root : z * z = w * v) (position : w * q = z * p) (point : x = z * v⁻¹) :
    x = p * q⁻¹ := by
  have wEq : w = z * p * q⁻¹ := by
    calc
      w = (w * q) * q⁻¹ := by group
      _ = z * p * q⁻¹ := by rw [position]
  have vEq : v = q * p⁻¹ * z := by
    calc
      v = w⁻¹ * (w * v) := by group
      _ = w⁻¹ * (z * z) := by rw [root]
      _ = q * p⁻¹ * z := by rw [wEq]; group
  rw [point, vEq]
  group

end FreeGroupCenterpoles
