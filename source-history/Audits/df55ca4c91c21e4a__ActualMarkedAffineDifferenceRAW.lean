import CannasHarness.Chapter30MarkedAffineClosedDifferencePrimitive
import Mathlib.GroupTheory.Perm.Sign

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 590000

noncomputable section
namespace Cannas.ActualCoisotropicAffine.RawDifference
open Set
open scoped ContDiff

private abbrev P := ℝ × ℝ
private abbrev Two := P [⋀^Fin 2]→L[ℝ] ℝ
private abbrev Cov := P →L[ℝ] ℝ
private def dx : Cov := ContinuousLinearMap.fst ℝ ℝ ℝ
private def dy : Cov := ContinuousLinearMap.snd ℝ ℝ ℝ
private def area : Two := markedExteriorOne (fun p : P => p.1 • dy) 0

private theorem area_apply (u v : P) : area ![u,v] = u.1*v.2-v.1*u.2 := by
  have hD : HasFDerivAt (fun p : P => p.1 • dy) (dx.smulRight dy) (0:P) :=
    dx.hasFDerivAt.smul_const dy
  rw [area,markedExteriorOne_on_slots hD,markedOneDerivativePair_apply]
  rfl

private def shearLike (p : P) : P := (p.1*(1+p.2),p.2)

private theorem shearSmooth : ContDiff ℝ ∞ shearLike :=
  (contDiff_fst.mul (contDiff_const.add contDiff_snd)).prodMk contDiff_snd

private theorem shearD (p : P) :
    HasFDerivAt shearLike ((p.1 • dy + (1+p.2) • dx).prod dy) p := by
  have hx : HasFDerivAt (fun q : P => q.1) dx p := dx.hasFDerivAt
  have hy : HasFDerivAt (fun q : P => q.2) dy p := dy.hasFDerivAt
  exact (hx.mul (hy.const_add 1)).prodMk hy

-- Actual changing transverse Jacobian; the signed difference is 1
-- (not 0 or -1) on the displayed ordered pair and point.
example :
    markedTwoDifference shearLike (fun _ : P => area) (fun _ : P => area) (2,1) ![(1,0),(0,1)] = 1 := by
  rw [markedTwoDifference,ContinuousAlternatingMap.sub_apply,markedTwoPullback_slots,(shearD (2,1)).fderiv,
    area_apply,area_apply]
  change (2*0+((1:ℝ)+1)*1)*1 - (2*1+(1+1)*0)*0 - (1*1-0*0) = 1
  norm_num

private theorem originalClosed (p : P) : markedExteriorTwo (fun _ : P => area) p = 0 := by
  rw [markedExteriorTwo,fderiv_const_apply]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ P ℝ)

-- Native closedness of the actual difference, with only the two
-- original closed forms supplied. No equation for the difference
-- is used as an input.
example (p : P) :
    markedExteriorTwo (markedTwoDifference shearLike (fun _ : P => area) (fun _ : P => area)) p = 0 := by
  exact (markedTwoDifference_smoothClosed (U := (univ : Set P)) (V := (univ : Set P))
    isOpen_univ isOpen_univ shearSmooth.contDiffOn (mapsTo_univ _ _)
    contDiffOn_const contDiffOn_const (fun q _ => originalClosed q) (fun q _ => originalClosed q)).2 p (mem_univ p)

private def shearLin (x : ℝ) : P →L[ℝ] P := (dx + x • dy).prod dy
private def shearInv (x : ℝ) : P →L[ℝ] P := (dx - x • dy).prod dy

private theorem shearLin_apply (x : ℝ) (p : P) : shearLin x p = (p.1+x*p.2,p.2) := rfl
private theorem shearInv_apply (x : ℝ) (p : P) : shearInv x p = (p.1-x*p.2,p.2) := rfl

private def A (x : ℝ) : P ≃L[ℝ] P :=
  ContinuousLinearEquiv.equivOfInverse (shearLin x) (shearInv x)
    (fun p => by rw [shearLin_apply,shearInv_apply]; simp)
    (fun p => by rw [shearInv_apply,shearLin_apply]; simp)

private theorem A_apply (x : ℝ) (p : P) : A x p = (p.1+x*p.2,p.2) := rfl

private theorem A_smooth : ContDiff ℝ ∞ (fun x : ℝ => (A x : P →L[ℝ] P)) := by
  let S : P →L[ℝ] P := dy.prod 0
  have he : (fun x : ℝ => (A x : P →L[ℝ] P)) =
      (fun x : ℝ => ContinuousLinearMap.id ℝ P + x • S) := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    change (v.1+x*v.2,v.2) = (v.1+x*v.2,v.2+x*0)
    simp
  rw [he]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private theorem A_preserves_area (x : ℝ) :
    area.compContinuousLinearMap (A x : P →L[ℝ] P) = area := by
  apply ContinuousAlternatingMap.ext
  intro a
  have ha : (![a 0,a 1] : Fin 2 → P) = a := by
    funext i
    fin_cases i <;> rfl
  have he : (⇑(A x : P →L[ℝ] P) ∘ ![a 0,a 1]) = ![A x (a 0),A x (a 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [← ha,ContinuousAlternatingMap.compContinuousLinearMap_apply,he,
    area_apply,area_apply,A_apply,A_apply]
  ring

private theorem shearLike_is_actual_jet : shearLike = markedAffineJet A := by
  funext p
  change (p.1*(1+p.2),p.2) = (p.1,0) + A p.1 (0,p.2)
  rw [A_apply]
  apply Prod.ext
  · change p.1*(1+p.2) = p.1+(0+p.1*p.2)
    ring
  · change p.2 = 0+p.2
    exact (zero_add _).symm

private abbrev G := Equiv.Perm (Fin 2)
local instance : TopologicalSpace G := ⊥
local instance : DiscreteTopology G := ⟨rfl⟩
private def trivial : G →* ℝ ≃L[ℝ] ℝ := 1

private theorem trivial_apply (g : G) (x : ℝ) : trivial g x = x := rfl
private theorem trivial_split (g : G) (p : P) : splitLinearRepresentation trivial trivial g p = p :=
  Prod.ext rfl rfl

private theorem trivial_continuous : Continuous (fun q : G × ℝ => trivial q.1 q.2) :=
  continuous_snd

-- Real affine IFT source, not a supplied inverse chart. It comes
-- from the exact earlier theorem with a shear jet depending on x.
-- The same two constant original forms then give actual relative δ
-- and the full zero first jet of its constructed primitive on it.
example :
    ∃ e : OpenPartialHomeomorph P P, (0:P) ∈ e.source ∧ (e : P → P) = shearLike ∧
      let δ := markedTwoDifference e (fun _ : P => area) (fun _ : P => area)
      let α := markedRadialPrimitive δ
      (∀ p ∈ e.source, markedExteriorTwo δ p = 0) ∧
      (∀ p ∈ markedRadialCore e.source, markedExteriorOne α p = δ p) ∧
      HasFDerivAt α (0 : P →L[ℝ] Cov) (0:P) := by
  have hAx (x : ℝ) (t : ℝ) : A x (t,0) = (t,0) := by
    rw [A_apply,mul_zero,add_zero]
  have hCov (g : G) (x : ℝ) (w : P) :
      A (trivial g x) (splitLinearRepresentation trivial trivial g w) =
        splitLinearRepresentation trivial trivial g (A x w) := by
    simp only [trivial_apply,trivial_split]
  obtain ⟨e,hp,_,he,_,_,hS,_,hInv,_,hEq,_⟩ :=
    exists_markedAffine_equivariant_open_realization trivial trivial trivial A
      (U := univ) isOpen_univ A_smooth.contDiffOn (fun x _ => hAx x)
      trivial_continuous trivial_continuous (fun g x _ _ w => hCov g x w)
      (x₀ := 0) (mem_univ _) (fun g => trivial_apply g 0)
      (S₀ := univ) (S₁ := univ) isOpen_univ isOpen_univ (mem_univ _) (mem_univ _)
  have hGroup (g : G) (_p : P) (u v : P) :
      (fun _ : P => area) (splitLinearRepresentation trivial trivial g _p)
          ![splitLinearRepresentation trivial trivial g u,splitLinearRepresentation trivial trivial g v] =
        (fun _ : P => area) _p ![u,v] := by
    simp only [trivial_split]
  have hMark (x : ℝ) (_ : (x,(0:ℝ)) ∈ e.source) :
      ContDiffAt ℝ ∞ (fun y => (A y : P →L[ℝ] P)) x ∧
      (∀ t : ℝ, A x (t,0) = (t,0)) ∧
      area.compContinuousLinearMap (A x : P →L[ℝ] P) = area :=
    ⟨A_smooth.contDiffAt,hAx x,A_preserves_area x⟩
  have hδ := actual_affine_window_closed_relative_difference trivial trivial trivial A e he hS hInv hEq
    (fun _ => area) (fun _ => area) contDiffOn_const contDiffOn_const
    (fun p _ => originalClosed p) (fun p _ => originalClosed p)
    (fun g p _ u v => hGroup g p u v) (fun g p _ u v => hGroup g p u v) hMark
  have hα := actual_affine_window_invariant_relative_primitive trivial trivial trivial A e he hS hInv hEq
    (fun _ => area) (fun _ => area) contDiffOn_const contDiffOn_const
    (fun p _ => originalClosed p) (fun p _ => originalClosed p)
    (fun g p _ u v => hGroup g p u v) (fun g p _ u v => hGroup g p u v) hMark
  exact ⟨e,hp,he.trans shearLike_is_actual_jet.symm,hδ.2.1,hα.2.2.2.1,(hα.2.2.2.2.1 0 hp).2⟩

#print axioms markedTwoDifference_exterior_balance
#print axioms markedTwoDifference_smoothClosed
#print axioms markedTwoDifference_zero_of_marked_affine_jet
#print axioms markedComparison_fderiv_equivariant
#print axioms markedTwoDifference_equivariant
#print axioms actual_affine_window_closed_relative_difference
#print axioms actual_affine_window_invariant_relative_primitive

end Cannas.ActualCoisotropicAffine.RawDifference
