import CannasHarness.Chapter30MarkedActualCompactOrbitAffineRealization
import Mathlib.GroupTheory.Perm.Sign

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 670000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Topology

private abbrev G := Equiv.Perm (Fin 2)
private abbrev Plane := ℝ × ℝ
local instance : TopologicalSpace G := ⊥
local instance : DiscreteTopology G := ⟨rfl⟩

private def sg : G →* ℝ ≃L[ℝ] ℝ :=
  (ContinuousLinearEquiv.smulLeft (G := ℝˣ) (R₁ := ℝ) (M₁ := ℝ)).comp
    ((Units.map (Int.castRingHom ℝ).toMonoidHom).comp Equiv.Perm.sign)

private theorem sg_apply (g : G) (x : ℝ) : sg g x = (↑(↑(Equiv.Perm.sign g) : ℤ) : ℝ) * x := rfl

private def flip : G := Equiv.swap (0 : Fin 2) 1

private theorem sg_flip (x : ℝ) : sg flip x = -x := by
  rw [sg_apply,flip,Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp

private theorem sg_cont : Continuous (fun q : G × ℝ => sg q.1 q.2) :=
  continuous_prod_of_discrete_left.mpr fun g => (sg g).continuous

local notation "R" => (splitLinearRepresentation sg sg)

private def sh (x : ℝ) : Plane →L[ℝ] Plane :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ) + x^2 • (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

private def shInv (x : ℝ) : Plane →L[ℝ] Plane :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ) - x^2 • (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem sh_apply (x : ℝ) (w : Plane) : sh x w = (w.1+x^2*w.2,w.2) := rfl
private theorem shInv_apply (x : ℝ) (w : Plane) : shInv x w = (w.1-x^2*w.2,w.2) := rfl

private def shear (x : ℝ) : Plane ≃L[ℝ] Plane :=
  ContinuousLinearEquiv.equivOfInverse (sh x) (shInv x)
    (fun p => by rw [sh_apply,shInv_apply]; simp)
    (fun p => by rw [shInv_apply,sh_apply]; simp)

private theorem shear_apply (x : ℝ) (p : Plane) : shear x p = (p.1+x^2*p.2,p.2) := rfl

private def hpart : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : Plane →L[ℝ] ℝ)

private theorem shear_clm (x : ℝ) :
    (shear x : Plane →L[ℝ] Plane) = ContinuousLinearMap.id ℝ Plane + x^2 • hpart := by
  apply ContinuousLinearMap.ext
  intro q
  change shear x q = q+x^2 • (q.2,(0:ℝ))
  rw [shear_apply]
  change (q.1+x^2*q.2,q.2) = (q.1+x^2*q.2,q.2+x^2*0)
  rw [mul_zero,add_zero]

private theorem shear_smooth : ContDiff ℝ ∞ (fun x => (shear x : Plane →L[ℝ] Plane)) := by
  have h : (fun x => (shear x : Plane →L[ℝ] Plane)) =
      fun x : ℝ => ContinuousLinearMap.id ℝ Plane + x^2 • hpart := funext shear_clm
  rw [h]
  exact contDiff_const.add ((contDiff_id.pow 2).smul contDiff_const)

private theorem shear_cov (g : G) (x : ℝ) (w : Plane) :
    shear (sg g x) (R g w) = R g (shear x w) := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h|h <;>
    simp [splitLinearRepresentation_apply,shear_apply,sg_apply,h,add_comm]

private theorem jet_apply (p : Plane) : markedAffineJet shear p = (p.1+p.1^2*p.2,p.2) := by
  change (p.1,(0:ℝ))+shear p.1 (0,p.2) = _
  rw [shear_apply]
  apply Prod.ext <;> simp

private def U : Set ℝ := Ioo (-2) 2
private def S : Set Plane := {p | |p.2| < 1/2}
private def K : Set Plane := markedSplitOrbit sg sg (1:ℝ)

private theorem Sb : IsOpen S := isOpen_lt (continuous_abs.comp continuous_snd) continuous_const

private theorem hBase (g : G) : sg g (1:ℝ) ∈ U := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h|h <;> norm_num [U,sg_apply,h,mem_Ioo]

private theorem KS : K ⊆ S := by
  rintro _ ⟨g,rfl⟩
  change |(R g ((1:ℝ),0)).2| < 1/2
  rw [splitLinearRepresentation_apply,map_zero]
  norm_num

private theorem rightMark : ((1:ℝ),0) ∈ K := by
  refine ⟨1,?_⟩
  change R 1 ((1:ℝ),0) = ((1:ℝ),0)
  exact congrArg (fun L : Plane ≃L[ℝ] Plane => L (1,0)) (map_one R)

private theorem leftMark : ((-1:ℝ),0) ∈ K := by
  refine ⟨flip,?_⟩
  change R flip ((1:ℝ),0) = ((-1:ℝ),0)
  rw [splitLinearRepresentation_apply,sg_flip,map_zero]

private theorem actual_realization :
    ∃ e : OpenPartialHomeomorph Plane Plane, MarkedCompactOrbitAffineRealization sg sg sg shear U S S 1 e :=
  exists_markedAffine_compact_orbit_open_realization sg sg sg shear isOpen_Ioo shear_smooth.contDiffOn
    (fun y _ v => by rw [shear_apply]; simp) sg_cont sg_cont
    (fun g y _ _ w => shear_cov g y w) hBase Sb Sb KS KS

-- One actual open realization contains both distinct marked orbit points
-- and the exact original equivariance, not just a chart at a fixed point.
example :
    ∃ e : OpenPartialHomeomorph Plane Plane, ((1:ℝ),0) ∈ e.source ∧ ((-1:ℝ),0) ∈ e.source ∧
      ((1:ℝ),0) ∈ e.target ∧ ((-1:ℝ),0) ∈ e.target ∧
      e '' K = K ∧ (e : Plane → Plane) = markedAffineJet shear ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p ∈ e.source, -p ∈ e.source ∧ e (-p) = -e p) ∧
      (∀ q ∈ e.target, -q ∈ e.target ∧ e.symm (-q) = -e.symm q) := by
  obtain ⟨e,H⟩ := actual_realization
  have hN (w : Plane) : R flip w = -w := by
    change R flip w = (-w.1,-w.2)
    rw [splitLinearRepresentation_apply,sg_flip,sg_flip]
  refine ⟨e,H.sourceOrbit rightMark,H.sourceOrbit leftMark,H.targetOrbit rightMark,H.targetOrbit leftMark,
    H.orbitImage,H.actualMap,H.forwardSmooth,H.inverseSmooth,?_,?_⟩
  · intro p hp
    exact ⟨by simpa only [hN] using (H.phase flip).1 hp,
      by simpa only [hN] using (H.phase flip).2.2.1 p hp⟩
  · intro q hq
    exact ⟨by simpa only [hN] using (H.phase flip).2.1 hq,
      by simpa only [hN] using (H.phase flip).2.2.2 q hq⟩

-- The explicit affine-jet function really collides even in the
-- permitted larger input patch, so the new neighborhood is essential.
-- Its marked derivative has genuine horizontal shear on a normal vector.
example :
    ∃ e : OpenPartialHomeomorph Plane Plane, K ⊆ e.source ∧ InjOn e e.source ∧
      ¬ InjOn e (((Prod.fst : Plane → ℝ) ⁻¹' U) ∩ S) ∧
      fderiv ℝ e ((1:ℝ),0) ((0:ℝ),1) = (1,1) := by
  obtain ⟨e,H⟩ := actual_realization
  refine ⟨e,H.sourceOrbit,e.injOn,?_,?_⟩
  · intro hinj
    let p : Plane := (-1,2/5)
    let q : Plane := (-3/2,2/5)
    have hp : p ∈ ((Prod.fst : Plane → ℝ) ⁻¹' U) ∩ S := by norm_num [p,U,S,mem_Ioo]
    have hq : q ∈ ((Prod.fst : Plane → ℝ) ⁻¹' U) ∩ S := by norm_num [q,U,S,mem_Ioo]
    have ht : e p = e q := by
      rw [H.actualMap]
      norm_num [jet_apply,p,q]
    have hf := congrArg (Prod.fst : Plane → ℝ) (hinj hp hq ht)
    norm_num [p,q] at hf
  · rw [(H.markedJet 1 (H.sourceOrbit rightMark)).2.fderiv]
    norm_num [shear_apply]

-- Independent literal product-neighborhood use of true compact
-- injectivity, with a large preassigned open that is not assumed injective.
example :
    ∃ W : Set Plane, IsOpen W ∧ K ⊆ W ∧ W ⊆ S ∧ InjOn (markedAffineJet shear) W := by
  obtain ⟨e,H⟩ := actual_realization
  have hF : ContinuousOn (markedAffineJet shear) S :=
    (markedAffineJet_contDiffOn shear (U := univ) shear_smooth.contDiffOn).continuousOn.mono (by
      intro p _
      exact mem_univ _)
  have hK := markedSplitOrbit_isCompact sg sg sg_cont sg_cont 1
  refine marked_compact_injective_neighborhood hK Sb KS hF
    (markedAffineJet_injOn_marked_orbit sg sg shear 1) ?_
  intro p hp
  exact ⟨e.source,e.open_source,H.sourceOrbit hp,by rw [← H.actualMap]; exact e.injOn⟩

#print axioms marked_compact_injective_neighborhood
#print axioms marked_open_image_of_local_realizations
#print axioms marked_glue_actual_local_affine_diffeomorphs
#print axioms markedSplitOrbit_isCompact
#print axioms markedAffineJet_injOn_marked_orbit
#print axioms markedAffineJet_image_marked_orbit
#print axioms marked_orbit_subset_actual_affine_windows
#print axioms exists_markedAffine_compact_orbit_open_realization
end Cannas.ActualCoisotropicAffine
