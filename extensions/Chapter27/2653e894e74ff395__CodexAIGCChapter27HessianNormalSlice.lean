import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Actual tangent kernel and normal quotient comparison for Atiyah's
transverse restriction of a Morse-Bott Hessian to a regular partial level. -/

set_option autoImplicit false
noncomputable section

open Function

namespace CannasHarness.Chapter27HessianNormalSlice

variable {E W : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]

/-- Transversality to the regular level tangent: every ambient vector
splits into a vector of the Hessian radical and a vector of the level
tangent. No dimension count is needed. -/
theorem exists_radical_add_level_tangent (K : Submodule ℝ E) (D : E →ₗ[ℝ] W)
    (hD : Surjective (D.comp K.subtype)) (x : E) :
    ∃ (k : K) (v : D.ker), x = k.val + v.val := by
  obtain ⟨k,hk⟩ := hD (D x)
  have hk' : D k.val = D x := hk
  let v : D.ker := ⟨x-k.val,by rw [LinearMap.mem_ker,map_sub,hk',sub_self]⟩
  exact ⟨k,v,by change x = k.val + (x-k.val); rw [add_comm,sub_add_cancel]⟩

theorem normal_map_surjective (K : Submodule ℝ E) (D : E →ₗ[ℝ] W)
    (hD : Surjective (D.comp K.subtype)) :
    Surjective (K.mkQ.comp D.ker.subtype) := by
  intro y
  obtain ⟨x,rfl⟩ := K.mkQ_surjective y
  obtain ⟨k,v,hx⟩ := exists_radical_add_level_tangent K D hD x
  refine ⟨v,?_⟩
  change K.mkQ v.val = K.mkQ x
  rw [hx,map_add]
  have hk : K.mkQ k.val = 0 := by rw [Submodule.mkQ_apply]; exact (Submodule.Quotient.mk_eq_zero K).2 k.property
  rw [hk,zero_add]

/-- The normal quotient of a transverse restriction is the original
normal quotient, by the literal inclusion of level tangent vectors. -/
theorem exists_normalQuotientEquiv (K : Submodule ℝ E) (D : E →ₗ[ℝ] W)
    (hD : Surjective (D.comp K.subtype)) :
    ∃ e : (D.ker ⧸ K.comap D.ker.subtype) ≃ₗ[ℝ] (E ⧸ K),
      ∀ v : D.ker, e ((K.comap D.ker.subtype).mkQ v) = K.mkQ v.val := by
  let f := K.mkQ.comp D.ker.subtype
  have hf : f.ker = K.comap D.ker.subtype := by
    simp only [f,LinearMap.ker_comp,Submodule.ker_mkQ]
  have hS := normal_map_surjective K D hD
  let e := f.quotKerEquivOfSurjective hS
  -- Change only the quotient relation via its explicitly checked equality.
  let A := Submodule.quotEquivOfEq (K.comap D.ker.subtype) f.ker hf.symm
  refine ⟨A.trans e,fun v ↦ ?_⟩
  exact f.quotKerEquivOfSurjective_apply_mk hS v

/-- The radical of the restricted Hessian is the intersection of the
ambient radical and the actual level tangent. Here the right radical
condition follows from symmetry for an actual Hessian. -/
theorem restricted_radical_iff (K : Submodule ℝ E) (D : E →ₗ[ℝ] W)
    (hD : Surjective (D.comp K.subtype)) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hK : ∀ x : E, x ∈ K ↔ ∀ y : E, B x y = 0)
    (hsym : ∀ x y, B x y = B y x)
    (v : D.ker) :
    (∀ w : D.ker, B v.val w.val = 0) ↔ v.val ∈ K := by
  constructor
  · intro hv
    apply (hK v.val).mpr
    intro y
    obtain ⟨k,w,hy⟩ := exists_radical_add_level_tangent K D hD y
    calc
      B v.val y = B v.val k.val + B v.val w.val := by rw [hy,map_add]
      _ = 0 := by rw [hv w,hsym v.val k.val,(hK k.val).mp k.property v.val,add_zero]
  · exact fun h w ↦ (hK v.val).mp h w.val

end CannasHarness.Chapter27HessianNormalSlice
