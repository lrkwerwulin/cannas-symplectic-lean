import CannasHarness.CodexAIGCChapter29NativeHirzebruchAction

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf
namespace CannasHarness.Delzant.Ch29Hirzebruch
local notation "S₃" => ReebUnitSphere 1

def hirzTwist (n : ℕ) (g : Circle) (p : S₃) : S₃ :=
  hirzDiagonalSphere (g^n) 1 p

theorem hirzTwist_continuous (n : ℕ) :
    Continuous (fun z : Circle × S₃ ↦ hirzTwist n z.1 z.2) := by
  let f : Circle × S₃ → (Circle × Circle) × S₃ := fun z ↦ ((z.1^n,1),z.2)
  have h₁ : Continuous (fun z : Circle × S₃ ↦ z.1) := continuous_fst
  have h₂ : Continuous (fun z : Circle × S₃ ↦ z.1 ^ n) := h₁.pow n
  have h₃ : Continuous (fun z : Circle × S₃ ↦ (z.1 ^ n, (1 : Circle))) :=
    h₂.prodMk continuous_const
  have hf : Continuous f := h₃.prodMk continuous_snd
  let d : (Circle × Circle) × S₃ → S₃ := fun v ↦ hirzDiagonalSphere v.1.1 v.1.2 v.2
  have h : Continuous (d ∘ f) := hirzDiagonalSphere_continuous.comp hf
  have he : (fun z : Circle × S₃ ↦ hirzTwist n z.1 z.2) = d ∘ f := rfl
  rw [he]
  exact h

theorem hirzTwist_one (n : ℕ) (p : S₃) : hirzTwist n 1 p = p := by
  unfold hirzTwist
  rw [one_pow,hirzDiagonalSphere_one]

theorem hirzCoord_scale_0 (a : Circle) (p : S₃) :
    hopfCoord0 (hopfCircleScale 1 a p) = (a:ℂ) * hopfCoord0 p :=
  congrFun (hopfCircleScale_coords 1 a p) (0 : Fin 2)

theorem hirzCoord_scale_1 (a : Circle) (p : S₃) :
    hopfCoord1 (hopfCircleScale 1 a p) = (a:ℂ) * hopfCoord1 p :=
  congrFun (hopfCircleScale_coords 1 a p) (1 : Fin 2)

theorem hirzTwist_detwist (n : ℕ) (a b c : Circle) (p : S₃) :
    hirzTwist n ((b*c)⁻¹) (hirzDiagonalSphere (a*b^n) a p) =
      hopfCircleScale 1 a (hirzTwist n c⁻¹ p) := by
  have h : (b*c)⁻¹ ^ n * (a*b^n) = a*(c⁻¹)^n := by
    calc
      _ = ((c⁻¹)^n * (b⁻¹)^n) * (a*b^n) := by rw [mul_inv_rev,mul_pow]
      _ = (c⁻¹)^n * ((b⁻¹)^n * (b^n*a)) := by rw [mul_assoc,mul_comm a]
      _ = (c⁻¹)^n * (((b⁻¹)^n*b^n)*a) := by rw [← mul_assoc ((b⁻¹)^n)]
      _ = _ := by rw [inv_pow b,inv_mul_cancel,one_mul,mul_comm]
  unfold hirzTwist
  apply hirzDiagonalSphere_eq_of_coords
  · simp only [hirzDiagonalSphere_0, hirzCoord_scale_0]
    rw [← mul_assoc,← Circle.coe_mul,h,Circle.coe_mul,mul_assoc]
  · simp only [hirzDiagonalSphere_1, hirzCoord_scale_1, Circle.coe_one, one_mul]
end CannasHarness.Delzant.Ch29Hirzebruch
