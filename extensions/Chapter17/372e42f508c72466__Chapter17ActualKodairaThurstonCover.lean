import CannasHarness.Chapter17ActualKodairaThurstonProperAction
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Homeomorph.Lemmas

/-! An actual evenly-covered neighborhood of every point in the orbit quotient.
The sheet label is the original discrete group and the map to the base is
literally the orbit projection. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

noncomputable section
open Set Function Topology

namespace CannasHarness.Ch17ActualKodairaThurston

instance actualPrintedGammaDiscreteSpace : TopologicalSpace PrintedGamma := ⊥
instance actualPrintedGammaDiscrete : DiscreteTopology PrintedGamma := ⟨rfl⟩

/-- Ordinary coordinate cubes of fixed radius 1/3 in the printed ℝ⁴. -/
def ktLocalCube (x : Phase) : Set Phase :=
  ⋂ i : Fin 4, (fun z : Phase => z i) ⁻¹' Ioo (x i-1/3) (x i+1/3)

theorem ktLocalCube_isOpen (x : Phase) : IsOpen (ktLocalCube x) :=
  isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

theorem ktLocalCube_self (x : Phase) : x ∈ ktLocalCube x := by
  apply mem_iInter.mpr
  intro i
  exact ⟨by linarith,by linarith⟩

theorem ktProjection_injOn_cube (x : Phase) : InjOn ktProjection (ktLocalCube x) := by
  intro z hz w hw hzw
  obtain ⟨γ,hγ⟩ := (ktProjection_eq_iff_exists_smul z w).1 hzw
  have h : γ = 1 := by
    apply actual_gamma_eq_one_of_coordinate_displacement_lt_one γ z
    intro i
    rw [hγ,abs_lt]
    have hz' : z i ∈ Ioo (x i-1/3) (x i+1/3) := mem_iInter.mp hz i
    have hw' : w i ∈ Ioo (x i-1/3) (x i+1/3) := mem_iInter.mp hw i
    exact ⟨by linarith only [hw'.1,hz'.2],by linarith only [hw'.2,hz'.1]⟩
  simpa [h] using hγ

/-- Distinct sheets are genuinely disjoint in the original real total space. -/
theorem ktCube_translates_pairwise_disjoint (x : Phase) :
    Pairwise (fun γ η : PrintedGamma =>
      Disjoint ((γ • ·) '' ktLocalCube x) ((η • ·) '' ktLocalCube x)) := by
  intro γ η hne
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
  have hzw := ktProjection_injOn_cube x hz hw
    ((ktProjection_smul γ z).symm.trans
      ((congrArg ktProjection he).symm.trans (ktProjection_smul η w)))
  subst w
  exact hne (IsCancelSMul.right_cancel γ η z he.symm)

theorem ktProjection_saturation_exact_sheets (U : Set Phase) :
    ktProjection ⁻¹' (ktProjection '' U) = ⋃ γ : PrintedGamma, (γ • ·) '' U := by
  ext w
  constructor
  · rintro ⟨z,hz,hzw⟩
    obtain ⟨γ,hγ⟩ := (ktProjection_eq_iff_exists_smul z w).1 hzw
    exact mem_iUnion.mpr ⟨γ,z,hz,hγ⟩
  · intro h
    obtain ⟨γ,z,hz,rfl⟩ := mem_iUnion.mp h
    exact ⟨z,hz,(ktProjection_smul γ z).symm⟩

/-- The undeformed base branch, using the actual orbit projection on the cube. -/
def ktCubeBranch (x : Phase) : OpenPartialHomeomorph Phase ActualKTQuotient :=
  OpenPartialHomeomorph.ofContinuousOpen
    ((ktProjection_injOn_cube x).toPartialEquiv ktProjection (ktLocalCube x))
    ktProjection_isOpenQuotientMap.continuous.continuousOn
    ktProjection_isOpenQuotientMap.isOpenMap (ktLocalCube_isOpen x)

@[simp] theorem ktCubeBranch_source (x : Phase) : (ktCubeBranch x).source = ktLocalCube x := rfl
@[simp] theorem ktCubeBranch_target (x : Phase) :
    (ktCubeBranch x).target = ktProjection '' ktLocalCube x := rfl
@[simp] theorem ktCubeBranch_apply (x z : Phase) : ktCubeBranch x z = ktProjection z := rfl

theorem ktProjection_isLocalHomeomorph : IsLocalHomeomorph ktProjection :=
  IsLocalHomeomorph.mk _ fun x => ⟨ktCubeBranch x,ktLocalCube_self x,fun _ _ => rfl⟩

private def coveringValue (U : Set Phase) (zg : U × PrintedGamma) :
    (ktProjection ⁻¹' (ktProjection '' U) : Set Phase) :=
  ⟨zg.2 • (zg.1 : Phase), ⟨zg.1,zg.1.2,(ktProjection_smul zg.2 zg.1).symm⟩⟩

private theorem coveringValue_bijective (U : Set Phase) (hU : InjOn ktProjection U) :
    Bijective (coveringValue U) := by
  constructor
  · rintro ⟨z,γ⟩ ⟨w,η⟩ h
    have he : γ • (z : Phase) = η • (w : Phase) := congrArg Subtype.val h
    have hzw : (z : Phase) = (w : Phase) := hU z.2 w.2
      ((ktProjection_smul γ z).symm.trans ((congrArg ktProjection he).trans (ktProjection_smul η w)))
    obtain rfl : z = w := Subtype.ext hzw
    exact Prod.ext rfl (IsCancelSMul.right_cancel γ η (z : Phase) he)
  · rintro ⟨w,⟨z,hz,hzw⟩⟩
    obtain ⟨γ,hγ⟩ := (ktProjection_eq_iff_exists_smul z w).1 hzw
    exact ⟨(⟨z,hz⟩,γ),Subtype.ext hγ⟩

private theorem coveringValue_continuous (U : Set Phase) : Continuous (coveringValue U) := by
  apply continuous_induced_rng.mpr
  exact continuous_prod_of_discrete_right.mpr fun γ =>
    (continuous_const_smul γ).comp continuous_subtype_val

private theorem coveringValue_open (U : Set Phase) (hU : IsOpen U) : IsOpenMap (coveringValue U) := by
  intro V hV
  let slice (γ : PrintedGamma) : Set U := (fun u : U => (u,γ)) ⁻¹' V
  let ambient := ⋃ γ : PrintedGamma, (fun u : U => γ • (u : Phase)) '' slice γ
  have ho : IsOpen ambient := isOpen_iUnion fun γ =>
    ((isOpenMap_smul γ).comp hU.isOpenMap_subtype_val) _
      (hV.preimage (continuous_id.prodMk continuous_const))
  have he : coveringValue U '' V =
      ((↑) : (ktProjection ⁻¹' (ktProjection '' U) : Set Phase) → Phase) ⁻¹' ambient := by
    ext w
    constructor
    · rintro ⟨⟨z,γ⟩,hz,e⟩
      exact mem_iUnion.mpr ⟨γ,z,hz,congrArg Subtype.val e⟩
    · intro h
      obtain ⟨γ,z,hz,e⟩ := mem_iUnion.mp h
      exact ⟨(z,γ),hz,Subtype.ext e⟩
  rw [he]
  exact ho.preimage continuous_subtype_val

/-- Deck transport gives a homeomorphism, not just a bijection of sheets. -/
def ktTransportHomeomorph (U : Set Phase) (ho : IsOpen U) (hi : InjOn ktProjection U) :
    U × PrintedGamma ≃ₜ (ktProjection ⁻¹' (ktProjection '' U) : Set Phase) :=
  (Equiv.ofBijective (coveringValue U) (coveringValue_bijective U hi)).toHomeomorphOfContinuousOpen
    (coveringValue_continuous U) (coveringValue_open U ho)

theorem ktTransportHomeomorph_apply (U : Set Phase) (ho : IsOpen U)
    (hi : InjOn ktProjection U) (z : U) (γ : PrintedGamma) :
    (ktTransportHomeomorph U ho hi (z,γ) : Phase) = γ • (z : Phase) := rfl

/-- Exact pointwise product trivialization of the true quotient projection over
the open image of the chosen cube. It preserves the projection to the base. -/
def ktEvenlyCoveredHomeomorph (x : Phase) :
    (ktProjection ⁻¹' (ktProjection '' ktLocalCube x) : Set Phase) ≃ₜ
      (ktProjection '' ktLocalCube x) × PrintedGamma :=
  (ktTransportHomeomorph (ktLocalCube x) (ktLocalCube_isOpen x) (ktProjection_injOn_cube x)).symm.trans
    ((ktCubeBranch x).toHomeomorphSourceTarget.prodCongr (Homeomorph.refl PrintedGamma))

theorem ktEvenlyCoveredHomeomorph_projection (x : Phase)
    (w : (ktProjection ⁻¹' (ktProjection '' ktLocalCube x) : Set Phase)) :
    (ktEvenlyCoveredHomeomorph x w).1.val = ktProjection w := by
  let e := ktTransportHomeomorph (ktLocalCube x) (ktLocalCube_isOpen x) (ktProjection_injOn_cube x)
  let p := e.symm w
  change ktProjection (p.1 : Phase) = ktProjection (w : Phase)
  have h : p.2 • (p.1 : Phase) = (w : Phase) := congrArg Subtype.val (e.apply_symm_apply w)
  rw [← h,ktProjection_smul]

/-- The full definition-level covering conclusion: open windows on the original
quotient, open exact preimages, and a projection-preserving product with the
original discrete group. -/
theorem ktProjection_has_actual_evenly_covered_windows (q : ActualKTQuotient) :
    ∃ U : Set ActualKTQuotient, q ∈ U ∧ IsOpen U ∧ IsOpen (ktProjection ⁻¹' U) ∧
      ∃ e : (ktProjection ⁻¹' U : Set Phase) ≃ₜ U × PrintedGamma,
        ∀ w, (e w).1.val = ktProjection w := by
  obtain ⟨x,rfl⟩ := ktProjection_isOpenQuotientMap.surjective q
  let U := ktProjection '' ktLocalCube x
  have hU := ktProjection_isOpenQuotientMap.isOpenMap _ (ktLocalCube_isOpen x)
  exact ⟨U,⟨x,ktLocalCube_self x,rfl⟩,hU,hU.preimage ktProjection_isOpenQuotientMap.continuous,
    ktEvenlyCoveredHomeomorph x,ktEvenlyCoveredHomeomorph_projection x⟩

/-- Actual point fibers are discrete in the induced topology from Phase. -/
theorem ktProjection_actualFiber_discrete (q : ActualKTQuotient) :
    DiscreteTopology (ktProjection ⁻¹' ({q} : Set ActualKTQuotient)) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro z
  have he : ({z} : Set (ktProjection ⁻¹' ({q} : Set ActualKTQuotient))) =
      ((↑) : (ktProjection ⁻¹' ({q} : Set ActualKTQuotient)) → Phase) ⁻¹' ktLocalCube z := by
    ext w
    constructor
    · intro h
      have hwz : w = z := mem_singleton_iff.mp h
      rw [hwz]
      exact ktLocalCube_self z
    · intro h
      have hwq : ktProjection w = q := w.2
      have hzq : ktProjection z = q := z.2
      have hwz := ktProjection_injOn_cube (z : Phase) h (ktLocalCube_self z) (hwq.trans hzq.symm)
      exact mem_singleton_iff.mpr (Subtype.ext hwz)
  rw [he]
  exact (ktLocalCube_isOpen z).preimage continuous_subtype_val

/-- The actual orbit of a point, with its induced topology, is homeomorphic
to the original discrete subgroup by evaluation at that point. -/
def ktProjection_fiberHomeomorph (x : Phase) :
    PrintedGamma ≃ₜ (ktProjection ⁻¹' ({ktProjection x} : Set ActualKTQuotient)) := by
  letI := ktProjection_actualFiber_discrete (ktProjection x)
  let f (γ : PrintedGamma) : (ktProjection ⁻¹' ({ktProjection x} : Set ActualKTQuotient)) :=
    ⟨γ • x,ktProjection_smul γ x⟩
  have hf : Bijective f := by
    constructor
    · intro γ η h
      exact IsCancelSMul.right_cancel γ η x (congrArg Subtype.val h)
    · rintro ⟨w,hw⟩
      obtain ⟨γ,hγ⟩ := (ktProjection_eq_iff_exists_smul x w).1 (show ktProjection w = ktProjection x from hw).symm
      exact ⟨γ,Subtype.ext hγ⟩
  exact (Equiv.ofBijective f hf).toHomeomorphOfDiscrete

/-- Definition-level covering property with the actual point fiber as sheet model. -/
theorem ktProjection_has_actual_fiber_cover_windows (q : ActualKTQuotient) :
    ∃ U : Set ActualKTQuotient, q ∈ U ∧ IsOpen U ∧ IsOpen (ktProjection ⁻¹' U) ∧
      ∃ e : (ktProjection ⁻¹' U : Set Phase) ≃ₜ U × (ktProjection ⁻¹' ({q} : Set ActualKTQuotient)),
        ∀ w, (e w).1.val = ktProjection w := by
  obtain ⟨x,rfl⟩ := ktProjection_isOpenQuotientMap.surjective q
  let U := ktProjection '' ktLocalCube x
  have hU := ktProjection_isOpenQuotientMap.isOpenMap _ (ktLocalCube_isOpen x)
  let e := (ktEvenlyCoveredHomeomorph x).trans ((Homeomorph.refl U).prodCongr (ktProjection_fiberHomeomorph x))
  exact ⟨U,⟨x,ktLocalCube_self x,rfl⟩,hU,hU.preimage ktProjection_isOpenQuotientMap.continuous,
    e,ktEvenlyCoveredHomeomorph_projection x⟩

#print axioms ktProjection_injOn_cube
#print axioms ktCube_translates_pairwise_disjoint
#print axioms ktProjection_saturation_exact_sheets
#print axioms ktProjection_isLocalHomeomorph
#print axioms ktTransportHomeomorph
#print axioms ktEvenlyCoveredHomeomorph_projection
#print axioms ktProjection_has_actual_evenly_covered_windows
#print axioms ktProjection_actualFiber_discrete
#print axioms ktProjection_fiberHomeomorph
#print axioms ktProjection_has_actual_fiber_cover_windows

end CannasHarness.Ch17ActualKodairaThurston
