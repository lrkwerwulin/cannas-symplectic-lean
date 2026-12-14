import CannasHarness.Chapter12HW08ActualSymplecticAction
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.NoncommRing

/-! Algebraic support in the actual continuous-operator carrier. The
original finite-dimensional alternating pair argument is not counted
as new; its historical module uses a missing BilinearForm.Properties
object. No old source is replayed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
noncomputable section
open Set Function Module
namespace CannasHarness.Smooth.Ch12HW08SymplecticTopology
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure ActualSymplecticPairSplit (B : ActualSymplecticForms E) where
  rest : Submodule ℝ E
  decomp : E ≃ₗ[ℝ] ((ℝ×ℝ)×rest)
  remaining : ActualSymplecticForms rest
  eval : ∀ x y : E, B.1 x y =
    (decomp x).1.1*(decomp y).1.2-(decomp x).1.2*(decomp y).1.1+
      remaining.1 (decomp x).2 (decomp y).2

theorem actual_symplectic_pair_split_support (B : ActualSymplecticForms E)
    (u v : E) (huv : B.1 u v=1) : Nonempty (ActualSymplecticPairSplit B) := by
  let W := (B.1 u).ker ⊓ (B.1 v).ker
  let b := B.1
  have hUV : b u v=1 := huv
  have hD (x : E) : b x x=0 := B.2.1 x
  have hvu : b v u= -1 := by
    rw [actual_symplectic_form_skew B v u,huv]
  let P : E →ₗ[ℝ] E :=
    LinearMap.id - (b.flip v).toLinearMap.smulRight u - (b u).toLinearMap.smulRight v
  have hP (x : E) : P x=x-(b x v) • u-(b u x) • v := rfl
  have hPm (x : E) : P x∈W := by
    change b u (P x)=0 ∧ b v (P x)=0
    rw [hP]
    constructor
    · simp [map_sub,map_smul,smul_eq_mul,hD,hUV]
    · simp only [map_sub,map_smul,smul_eq_mul,hD,hvu,mul_zero,sub_zero]
      have hs : b v x = -b x v := actual_symplectic_form_skew B v x
      linarith only [hs]
  let F : E →ₗ[ℝ] ((ℝ×ℝ)×W) :=
    ((b.flip v).toLinearMap.prod (b u).toLinearMap).prod (P.codRestrict W hPm)
  let G : ((ℝ×ℝ)×W) → E := fun p => p.1.1 • u+p.1.2 • v+(p.2 : E)
  have hGF (x : E) : G (F x)=x := by
    change (b x v) • u+(b u x) • v+P x=x
    rw [hP]
    abel_nf
  have hOrth (w : W) : b u w=0 ∧ b v w=0 ∧ b w u=0 ∧ b w v=0 := by
    have h : b u w=0 ∧ b v w=0 := w.2
    have hu' : b w u = -b u w := actual_symplectic_form_skew B (w:E) u
    have hv' : b w v = -b v w := actual_symplectic_form_skew B (w:E) v
    exact ⟨h.1,h.2,by rw [hu',h.1,neg_zero],by rw [hv',h.2,neg_zero]⟩
  have hFG (p : (ℝ×ℝ)×W) : F (G p)=p := by
    obtain ⟨⟨a,c⟩,w⟩ := p
    let x : E := a • u+c • v+(w:E)
    have ha : b x v=a := by
      simp [x,map_add,add_apply,map_smul,smul_apply,smul_eq_mul,hUV,hD,(hOrth w).2.2.2]
    have hc : b u x=c := by
      simp [x,map_add,map_smul,smul_eq_mul,hD,hUV,(hOrth w).1]
    apply Prod.ext
    · exact Prod.ext ha hc
    · apply Subtype.ext
      change P x=(w:E)
      rw [hP,ha,hc]
      dsimp only [x]
      abel_nf
  let D : E ≃ₗ[ℝ] ((ℝ×ℝ)×W) := {F with invFun:=G,left_inv:=hGF,right_inv:=hFG}
  have hDecomp (x : E) : (D x).1.1 • u+(D x).1.2 • v+((D x).2:E)=x := hGF x
  let C : SympBilin W := b.bilinearComp W.subtypeL W.subtypeL
  have hZero (z : W) (hz : ∀ w : W, C z w=0) : z=0 := by
    apply Subtype.ext
    apply (actual_symplectic_left_kernel_zero B (z:E)).1
    intro y
    have hzu := (hOrth z).2.2.1
    have hzv := (hOrth z).2.2.2
    have hzy : b z ((D y).2:E)=0 := hz (D y).2
    calc
      _ = b z ((D y).1.1 • u+(D y).1.2 • v+((D y).2:E)) :=
        congrArg (b (z:E)) (hDecomp y).symm
      _ = 0 := by simp [map_add,map_smul,smul_eq_mul,hzu,hzv,hzy]
  have hInj : Function.Injective C := by
    intro z w h
    apply sub_eq_zero.mp
    apply hZero
    intro y
    rw [map_sub,sub_apply,h,sub_self]
  let C' : ActualSymplecticForms W := ⟨C,⟨fun w => B.2.1 (w:E),hInj⟩⟩
  refine ⟨⟨W,D,C',?_⟩⟩
  intro x y
  have hx := hOrth (D x).2
  have hy := hOrth (D y).2
  calc
    _ = b ((D x).1.1 • u+(D x).1.2 • v+((D x).2:E))
        ((D y).1.1 • u+(D y).1.2 • v+((D y).2:E)) :=
      congrArg₂ (fun a c : E => b a c) (hDecomp x).symm (hDecomp y).symm
    _ = _ := by
      change _ = (D x).1.1*(D y).1.2-(D x).1.2*(D y).1.1+
        b ((D x).2:E) ((D y).2:E)
      simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,
        hD,hUV,hvu,hx.2.2.1,hx.2.2.2,hy.1,hy.2.1]
      ring

theorem actual_symplectic_pair_split_exists_support (B : ActualSymplecticForms E)
    (hpos : 0<finrank ℝ E) : Nonempty (ActualSymplecticPairSplit B) := by
  letI := Module.nontrivial_of_finrank_pos (R:=ℝ) hpos
  obtain ⟨u,hu⟩ := exists_ne (0:E)
  obtain ⟨v,hv⟩ : ∃ v : E, B.1 u v≠0 := by
    by_contra! hz
    exact hu ((actual_symplectic_left_kernel_zero B u).1 hz)
  have e : B.1 u ((B.1 u v)⁻¹ • v)=1 := by
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]
  exact actual_symplectic_pair_split_support B u ((B.1 u v)⁻¹ • v) e

theorem actual_symplectic_pair_split_dimension_support [FiniteDimensional ℝ E]
    {B : ActualSymplecticForms E} (P : ActualSymplecticPairSplit B) :
    finrank ℝ E=2+finrank ℝ P.rest := by
  simpa only [Module.finrank_prod,finrank_self] using P.decomp.finrank_eq

private theorem actual_symplectic_transitivity_induction (n : ℕ) :
    ∀ (X Y : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
      (B : ActualSymplecticForms X) (C : ActualSymplecticForms Y),
      finrank ℝ X=n → finrank ℝ Y=n →
      ∃ A : X ≃ₗ[ℝ] Y, ∀ x y : X, C.1 (A x) (A y)=B.1 x y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X Y _ _ _ _ _ _ B C hx hy
    by_cases hn : n=0
    · refine ⟨LinearEquiv.ofFinrankEq X Y (hx.trans hy.symm),?_⟩
      intro x y
      have h0 : x=0 := (finrank_zero_iff_forall_zero.mp (hx.trans hn)) x
      rw [h0]
      simp
    · have hp : 0<n := Nat.pos_of_ne_zero hn
      obtain ⟨P⟩ := actual_symplectic_pair_split_exists_support B (hx.symm ▸ hp)
      obtain ⟨Q⟩ := actual_symplectic_pair_split_exists_support C (hy.symm ▸ hp)
      have pD := hx.symm.trans (actual_symplectic_pair_split_dimension_support P)
      have qD := hy.symm.trans (actual_symplectic_pair_split_dimension_support Q)
      have hpL : finrank ℝ P.rest<n := by omega
      have hqL : finrank ℝ Q.rest=finrank ℝ P.rest := by omega
      obtain ⟨K,hK⟩ := ih (finrank ℝ P.rest) hpL P.rest Q.rest
        P.remaining Q.remaining rfl hqL
      let L := LinearEquiv.prodCongr (LinearEquiv.refl ℝ (ℝ×ℝ)) K
      let A := P.decomp.trans (L.trans Q.decomp.symm)
      have hA (x : X) : Q.decomp (A x)=((P.decomp x).1,K (P.decomp x).2) :=
        Q.decomp.apply_symm_apply _
      refine ⟨A,fun x y => ?_⟩
      rw [Q.eval (A x) (A y),P.eval x y,hA x,hA y]
      simp only [hK]

theorem actual_symplectic_topological_action_transitive_support [FiniteDimensional ℝ E]
    (B C : ActualSymplecticForms E) :
    ∃ A : SympGL E, A • B=C := by
  obtain ⟨L,hL⟩ := actual_symplectic_transitivity_induction (finrank ℝ E) E E B C rfl rfl
  let A : SympGL E := L.toContinuousLinearEquiv.toUnit
  refine ⟨A,?_⟩
  apply Subtype.ext
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
  change (A • B).1 x y=C.1 x y
  rw [actual_symplectic_action_literal]
  have h := (hL ((↑A⁻¹:SympEnd E) x) ((↑A⁻¹:SympEnd E) y)).symm
  change B.1 ((↑A⁻¹:SympEnd E) x) ((↑A⁻¹:SympEnd E) y)=
    C.1 ((A:SympEnd E) ((↑A⁻¹:SympEnd E) x)) ((A:SympEnd E) ((↑A⁻¹:SympEnd E) y)) at h
  simpa only [actual_symplectic_unit_right] using h

#print axioms actual_symplectic_pair_split_support
#print axioms actual_symplectic_topological_action_transitive_support
end CannasHarness.Smooth.Ch12HW08SymplecticTopology
