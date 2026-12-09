import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-! The common-moment coisotropic interpolation at the actual zero level
in Cannas da Silva, Lemma 30.6 (p. 193 / PDF leaf 201, block b005).
The two tensors need agree only on tangent vectors in the moment kernel;
equality on all ambient vectors and a second nondegeneracy premise are
not assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
noncomputable section

namespace NativeCoisotropicMoserPencil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Dual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev TwoTensor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] Dual E

def pencil (Ω₀ Ω₁ : TwoTensor E) (t : ℝ) : TwoTensor E :=
  (1-t) • Ω₀ + t • Ω₁

theorem pencil_apply (Ω₀ Ω₁ : TwoTensor E) (t : ℝ) (v w : E) :
    pencil Ω₀ Ω₁ t v w = (1-t)*Ω₀ v w + t*Ω₁ v w := by
  simp [pencil,smul_eq_mul]

theorem pencil_skew (Ω₀ Ω₁ : TwoTensor E) (t : ℝ)
    (h₀ : ∀ a b, Ω₀ a b = -Ω₀ b a) (h₁ : ∀ a b, Ω₁ a b = -Ω₁ b a) (v w : E) :
    pencil Ω₀ Ω₁ t v w = -pencil Ω₀ Ω₁ t w v := by
  rw [pencil_apply,pencil_apply,h₀ v w,h₁ v w]
  ring

theorem pencil_common_moment (Ω₀ Ω₁ : TwoTensor E) (t : ℝ) (X : E)
    (dμ : Dual E) (h₀ : Ω₀ X = dμ) (h₁ : Ω₁ X = dμ) :
    pencil Ω₀ Ω₁ t X = dμ := by
  apply ContinuousLinearMap.ext
  intro v
  rw [pencil_apply,h₀,h₁]
  ring

/-- The common-moment direction already places any radical vector in the
level tangent. Since the zero-level restrictions agree, its original
symplectic partner is proportional to dμ, hence the vector is proportional
to X; the actual transverse direction then kills that scalar. -/
theorem pencil_injective_of_common_level
    (Ω₀ : E ≃L[ℝ] Dual E) (Ω₁ : TwoTensor E) (dμ : Dual E) (X N : E)
    (hN : dμ N = 1)
    (h₀ : ∀ a b, Ω₀ a b = -Ω₀ b a) (h₁ : ∀ a b, Ω₁ a b = -Ω₁ b a)
    (hm₀ : Ω₀ X = dμ) (hm₁ : Ω₁ X = dμ)
    (hTan : ∀ v w, dμ v = 0 → dμ w = 0 → Ω₁ v w = Ω₀ v w)
    (t : ℝ) :
    Function.Injective (pencil Ω₀.toContinuousLinearMap Ω₁ t) := by
  let M := pencil Ω₀.toContinuousLinearMap Ω₁ t
  have hMX : M X = dμ := pencil_common_moment Ω₀.toContinuousLinearMap Ω₁ t X dμ hm₀ hm₁
  have hsk (v w : E) : M v w = -M w v :=
    pencil_skew Ω₀.toContinuousLinearMap Ω₁ t h₀ h₁ v w
  have hrad (v : E) (hv : M v = 0) : v = 0 := by
    have hvtan : dμ v = 0 := by
      rw [← hMX]
      rw [hsk X v,hv]
      simp
    have hker (w : E) (hw : dμ w = 0) : Ω₀ v w = 0 := by
      have h := congrArg (fun L : Dual E ↦ L w) hv
      change pencil Ω₀.toContinuousLinearMap Ω₁ t v w = 0 at h
      rw [pencil_apply,hTan v w hvtan hw] at h
      change (1-t)*Ω₀ v w + t*Ω₀ v w = 0 at h
      have he : (1-t)*Ω₀ v w + t*Ω₀ v w = Ω₀ v w := by ring
      exact he.symm.trans h
    let c := Ω₀ v N
    have hfac : Ω₀ v = c • dμ := by
      apply ContinuousLinearMap.ext
      intro w
      let z := w - dμ w • N
      have hz : dμ z = 0 := by simp [z,map_sub,map_smul,smul_eq_mul,hN]
      have h := hker z hz
      change (Ω₀ v) (w - dμ w • N) = 0 at h
      rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h
      simpa [c,smul_eq_mul,mul_comm] using h
    have hvX : v = c • X := Ω₀.injective (by rw [map_smul,hm₀,hfac])
    have h := congrArg (fun L : Dual E ↦ L N) hv
    change M v N = 0 at h
    rw [hvX,map_smul,hMX] at h
    have hcz : c = 0 := by simpa [smul_eq_mul,hN] using h
    simp [hvX,hcz]
  intro v w h
  exact sub_eq_zero.mp (hrad (v-w) (by rw [map_sub,h,sub_self]))

/-- The same interpolation is nondegenerate in the finite-dimensional
real cotangent duality, for all interpolation parameters. -/
theorem pencil_bijective_of_common_level [FiniteDimensional ℝ E]
    (Ω₀ : E ≃L[ℝ] Dual E) (Ω₁ : TwoTensor E) (dμ : Dual E) (X N : E)
    (hN : dμ N = 1)
    (h₀ : ∀ a b, Ω₀ a b = -Ω₀ b a) (h₁ : ∀ a b, Ω₁ a b = -Ω₁ b a)
    (hm₀ : Ω₀ X = dμ) (hm₁ : Ω₁ X = dμ)
    (hTan : ∀ v w, dμ v = 0 → dμ w = 0 → Ω₁ v w = Ω₀ v w)
    (t : ℝ) :
    Function.Bijective (pencil Ω₀.toContinuousLinearMap Ω₁ t) := by
  have hi := pencil_injective_of_common_level Ω₀ Ω₁ dμ X N hN h₀ h₁ hm₀ hm₁ hTan t
  refine ⟨hi,?_⟩
  let K := Ω₀.symm.toContinuousLinearMap.comp (pencil Ω₀.toContinuousLinearMap Ω₁ t)
  have hK : Function.Injective K.toLinearMap := Ω₀.symm.injective.comp hi
  have hS := LinearMap.surjective_of_injective hK
  intro α
  obtain ⟨v,hv⟩ := hS (Ω₀.symm α)
  exact ⟨v,Ω₀.symm.injective hv⟩

end NativeCoisotropicMoserPencil
