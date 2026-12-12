import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000
noncomputable section

open Set Function Module
namespace CannasHarness.Smooth.HW08ActualHomogeneous

universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- Direct removal of one standard symplectic pair, with the form retained on
the actual orthogonal complement. The ambient type need not have a metric or a basis. -/
structure NativeAlternatingPairSplit (B : LinearMap.BilinForm ℝ V) where
  rest : Submodule ℝ V
  coords : V ≃ₗ[ℝ] ((ℝ×ℝ)×rest)
  alternates : (B.restrict rest).IsAlt
  nondegenerate : (B.restrict rest).Nondegenerate
  formula : ∀ x y : V, B x y =
    (coords x).1.1*(coords y).1.2-(coords x).1.2*(coords y).1.1+
      B.restrict rest (coords x).2 (coords y).2

theorem nativeAlternatingPairSplit_of_pair (B : LinearMap.BilinForm ℝ V)
    (alt : B.IsAlt) (nondeg : B.Nondegenerate) (u v : V) (huv : B u v=1) :
    Nonempty (NativeAlternatingPairSplit B) := by
  let W := LinearMap.ker (B u) ⊓ LinearMap.ker (B v)
  let R : V→ₗ[ℝ] V :=
    LinearMap.id - (B.flip v).smulRight u - (B u).smulRight v
  have hvu : B v u= -1 := by simpa only [huv] using (alt.neg_eq u v).symm
  have hR (x : V) : R x=x-(B x v) • u-(B u x) • v := rfl
  have hRm (x : V) : R x∈W := by
    change B u (R x)=0 ∧ B v (R x)=0
    rw [hR]
    constructor
    · simp [map_sub,map_smul,smul_eq_mul,alt.self_eq_zero,huv]
    · simp only [map_sub,map_smul,smul_eq_mul,alt.self_eq_zero,hvu,mul_zero,sub_zero]
      rw [←alt.neg_eq v x]
      ring
  let F : V→ₗ[ℝ] ((ℝ×ℝ)×W) := ((B.flip v).prod (B u)).prod (R.codRestrict W hRm)
  let G : ((ℝ×ℝ)×W)→V := fun p => p.1.1 • u+p.1.2 • v+(p.2 : V)
  have hGF (x : V) : G (F x)=x := by
    change (B x v) • u+(B u x) • v+R x=x
    rw [hR]
    abel
  have hFG (p : (ℝ×ℝ)×W) : F (G p)=p := by
    obtain ⟨⟨a,b⟩,w⟩ := p
    have hw : B u w=0 ∧ B v w=0 := w.property
    have hwv : B w v=0 := by rw [←alt.neg_eq v w,hw.2,neg_zero]
    let x : V := a • u+b • v+(w : V)
    have ha : B x v=a := by
      simp [x,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
        huv,alt.self_eq_zero,hwv]
    have hb : B u x=b := by
      simp [x,map_add,map_smul,smul_eq_mul,alt.self_eq_zero,huv,hw.1]
    apply Prod.ext
    · exact Prod.ext ha hb
    · apply Subtype.ext
      change R x=(w : V)
      rw [hR,ha,hb]
      dsimp only [x]
      abel
  let E : V ≃ₗ[ℝ] ((ℝ×ℝ)×W) := { F with invFun:=G, left_inv:=hGF, right_inv:=hFG }
  have decomp (x : V) : (E x).1.1 • u+(E x).1.2 • v+((E x).2 : V)=x := hGF x
  have hW (w : W) : B u w=0 ∧ B v w=0 ∧ B w u=0 ∧ B w v=0 := by
    have h : B u w=0 ∧ B v w=0 := w.property
    exact ⟨h.1,h.2,by rw [←alt.neg_eq u w,h.1,neg_zero],
      by rw [←alt.neg_eq v w,h.2,neg_zero]⟩
  have hL (z : W) (hz : ∀ w : W, B.restrict W z w=0) : z=0 := by
    apply Subtype.ext
    apply nondeg.1
    intro y
    have hzu := (hW z).2.2.1
    have hzv := (hW z).2.2.2
    have hzy : B z ((E y).2 : V)=0 := hz (E y).2
    calc
      B z y = B z ((E y).1.1 • u+(E y).1.2 • v+((E y).2 : V)) :=
        congrArg (B (z : V)) (decomp y).symm
      _ = 0 := by simp [map_add,map_smul,smul_eq_mul,hzu,hzv,hzy]
  have hN : (B.restrict W).Nondegenerate := by
    constructor
    · exact hL
    · intro z hz
      apply hL
      intro w
      have hzw : B w z=0 := hz w
      change B z w=0
      rw [←alt.neg_eq w z,hzw,neg_zero]
  refine ⟨⟨W,E,(fun w => alt (w : V)),hN,?_⟩⟩
  intro x y
  have hx := hW (E x).2
  have hy := hW (E y).2
  calc
    B x y = B ((E x).1.1 • u+(E x).1.2 • v+((E x).2 : V))
        ((E y).1.1 • u+(E y).1.2 • v+((E y).2 : V)) :=
      congrArg₂ (fun a b : V => B a b) (decomp x).symm (decomp y).symm
    _ = (E x).1.1*(E y).1.2-(E x).1.2*(E y).1.1+
        B.restrict W (E x).2 (E y).2 := by
      have hr : B.restrict W (E x).2 (E y).2 =
          B ((E x).2 : V) ((E y).2 : V) := rfl
      rw [hr]
      simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
        alt.self_eq_zero,huv,hvu,hx.2.2.1,hx.2.2.2,hy.1,hy.2.1]
      ring

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem nativeAlternatingPairSplit_exists (B : LinearMap.BilinForm ℝ V)
    (alt : B.IsAlt) (nondeg : B.Nondegenerate) (hpos : 0<finrank ℝ V) :
    Nonempty (NativeAlternatingPairSplit B) := by
  letI := Module.nontrivial_of_finrank_pos (R:=ℝ) hpos
  obtain ⟨u,hu⟩ := exists_ne (0 : V)
  obtain ⟨v,hv⟩ : ∃ v : V, B u v≠0 := by
    by_contra! hz
    exact hu (nondeg.1 u hz)
  have e : B u ((B u v)⁻¹ • v)=1 := by
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]
  exact nativeAlternatingPairSplit_of_pair B alt nondeg u ((B u v)⁻¹ • v) e

theorem NativeAlternatingPairSplit.finrank_eq {B : LinearMap.BilinForm ℝ V}
    (P : NativeAlternatingPairSplit B) : finrank ℝ V=2+finrank ℝ P.rest := by
  simpa only [Module.finrank_prod,finrank_self] using P.coords.finrank_eq

#print axioms nativeAlternatingPairSplit_of_pair
#print axioms nativeAlternatingPairSplit_exists
end CannasHarness.Smooth.HW08ActualHomogeneous
