import CannasHarness.Chapter24ActualWeightedCorrectedTripleRoot

/-! Cannas da Silva §24.5. Actual chosen phase-corrected representatives
for trips through three independent charts satisfy the precise local
compatibility up to one fixed true target point stabilizer. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 325000

noncomputable section
open Set Filter Function Topology

namespace CannasHarness.Chapter24ActualWeightedCoherentTriple

open Chapter24WeightedFiniteCoordinateChart Chapter24ActualWeightedResidualBall
  Chapter24ActualWeightedChosenPivotOverlap Chapter24ActualWeightedCorrectedTripleRoot

variable {n : ℕ} {w : Fin n → ℕ} {i j k : Fin n}
  {v : Transverse i} {u : Transverse j} {b : Transverse k}
  {r s t : ℝ} {x : Transverse i} {y : Transverse j} {z : Transverse k}

/-- The algebraic stabilizer transports agree exactly: each carries
the unmodified unit of the true complex scalar action. -/
theorem actualWeightedChosen_stabilizer_transport_comp
    (m₁ : ActualWeightedChosenPivotOverlap w i j v u r s x y)
    (m₂ : ActualWeightedChosenPivotOverlap w j k u b s t y z)
    (m₃ : ActualWeightedChosenPivotOverlap w i k v b r t x z)
    (g : actualWeightedAffineStabilizer w i x) :
    m₃.groupEquiv g = m₂.groupEquiv (m₁.groupEquiv g) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [m₃.groupEquiv_units,m₂.groupEquiv_units,m₁.groupEquiv_units]

structure ActualWeightedCoherentTriple
    (m₁ : ActualWeightedChosenPivotOverlap w i j v u r s x y)
    (m₂ : ActualWeightedChosenPivotOverlap w j k u b s t y z)
    (m₃ : ActualWeightedChosenPivotOverlap w i k v b r t x z) where
  neighborhood : Set (Transverse i)
  isOpen_neighborhood : IsOpen neighborhood
  center_mem : x ∈ neighborhood
  in_common : neighborhood ⊆ actualWeightedChosenTripleDomain m₁ m₂ m₃
  invariant : ∀ g : actualWeightedAffineStabilizer w i x,
    MapsTo (residualScale w i g.val) neighborhood neighborhood
  phase : actualWeightedAffineStabilizer w k z
  ratio_eq : ∀ a ∈ neighborhood,
    ((phase.val.val : ℂˣ) : ℂ) = actualWeightedChosenTripleRatio m₁ m₂ m₃ a
  comparison : ∀ a ∈ neighborhood,
    residualScale w k phase.val (m₃.map a) = m₂.map (m₁.map a)

theorem actualWeightedCoherentTriple_exists (hi : 0 < w i) (hj : 0 < w j) (hk : 0 < w k)
    (m₁ : ActualWeightedChosenPivotOverlap w i j v u r s x y)
    (m₂ : ActualWeightedChosenPivotOverlap w j k u b s t y z)
    (m₃ : ActualWeightedChosenPivotOverlap w i k v b r t x z) :
    Nonempty (ActualWeightedCoherentTriple m₁ m₂ m₃) := by
  let D := actualWeightedChosenTripleDomain m₁ m₂ m₃
  let R := actualWeightedChosenTripleRatio m₁ m₂ m₃
  have hxD : x ∈ D := actualWeightedChosenTripleDomain_center m₁ m₂ m₃
  have hOpen : IsOpen D := actualWeightedChosenTripleDomain_open m₁ m₂ m₃
  obtain ⟨g₀,hg₀,hgFix⟩ := actualWeightedChosenTripleRatio_on_common hj hk m₁ m₂ m₃ x hxD
  have hFix : residualScale w k g₀ z = z := by
    rwa [m₃.target_point_eq,m₁.target_point_eq,m₂.target_point_eq] at hgFix
  let g : actualWeightedAffineStabilizer w k z :=
    ⟨g₀,(actualWeightedAffineStabilizer_mem w k z g₀).2 hFix⟩
  let S := Set.range (fun h : Residual w k => ((h.val : ℂˣ) : ℂ))
  letI : Finite (Residual w k) := residual_finite w k hk
  let Others : Set ℂ := S \ ({R x} : Set ℂ)
  have hSf : S.Finite := Set.finite_range _
  have hOthers : Others.Finite := hSf.sdiff
  have hOpen' : IsOpen Othersᶜ := hOthers.isClosed.isOpen_compl
  have hSelf : R x ∈ Othersᶜ := fun h => h.2 rfl
  have hAvoid : ∀ᶠ a in 𝓝 x, R a ∈ Othersᶜ :=
    (actualWeightedChosenTripleRatio_continuousAt m₁ m₂ m₃).preimage_mem_nhds
      (hOpen'.mem_nhds hSelf)
  have hNear : {a : Transverse i | a ∈ D ∧ R a = R x} ∈ 𝓝 x := by
    filter_upwards [hAvoid,hOpen.mem_nhds hxD] with a hAway ha
    obtain ⟨h,hh,_⟩ := actualWeightedChosenTripleRatio_on_common hj hk m₁ m₂ m₃ a ha
    have hMem : R a ∈ S := ⟨h,hh⟩
    exact ⟨ha,by
      by_contra hn
      exact hAway ⟨hMem,hn⟩⟩
  obtain ⟨U₀,hU₀,hUOpen,hx₀⟩ := mem_nhds_iff.mp hNear
  let H := actualWeightedAffineStabilizer w i x
  letI : Finite (Residual w i) := residual_finite w i hi
  letI : Finite H := Finite.of_injective (fun a : H => a.val) Subtype.val_injective
  let U := ⋂ h : H, residualScale w i h.val ⁻¹' U₀
  have hUO : IsOpen U := isOpen_iInter_of_finite fun h =>
    hUOpen.preimage (actualWeightedResidual_isometry w i hi h.val).continuous
  have hxU : x ∈ U := by
    refine mem_iInter.mpr fun h => ?_
    change residualScale w i h.val x ∈ U₀
    rw [(actualWeightedAffineStabilizer_mem w i x h.val).1 h.property]
    exact hx₀
  have hSub : U ⊆ U₀ := by
    intro a ha
    have h := mem_iInter.mp ha (1 : H)
    change residualScale w i (1 : Residual w i) a ∈ U₀ at h
    have hOne : residualScale w i (1 : Residual w i) a = a := (residualAction w i).one_smul a
    rwa [hOne] at h
  have hInv : ∀ h : H, MapsTo (residualScale w i h.val) U U := by
    intro h a ha
    refine mem_iInter.mpr fun l => ?_
    change residualScale w i l.val (residualScale w i h.val a) ∈ U₀
    have hh := mem_iInter.mp ha (l*h)
    change residualScale w i (l.val*h.val) a ∈ U₀ at hh
    have he : residualScale w i (l.val*h.val) a =
        residualScale w i l.val (residualScale w i h.val a) :=
      (residualAction w i).mul_smul l.val h.val a
    rwa [he] at hh
  refine ⟨⟨U,hUO,hxU,fun _ ha => (hU₀ (hSub ha)).1,hInv,g,?_,?_⟩⟩
  · intro a ha
    exact hg₀.trans (hU₀ (hSub ha)).2.symm
  · intro a ha
    have hh := hU₀ (hSub ha)
    obtain ⟨h,hval,hEq⟩ := actualWeightedChosenTripleRatio_on_common hj hk m₁ m₂ m₃ a hh.1
    have he : h = g₀ := Subtype.ext (Units.ext (hval.trans (hh.2.trans hg₀.symm)))
    change residualScale w k g₀ (m₃.map a) = m₂.map (m₁.map a)
    rwa [he] at hEq

private theorem chosenImage_invariant
    (m : ActualWeightedChosenPivotOverlap w i j v u r s x y) {U : Set (Transverse i)}
    (hU : ∀ g : actualWeightedAffineStabilizer w i x, MapsTo (residualScale w i g.val) U U)
    (h : actualWeightedAffineStabilizer w j y) :
    MapsTo (residualScale w j h.val) (m.map '' U) (m.map '' U) := by
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨g,hg⟩ := m.groupEquiv.surjective h
  refine ⟨residualScale w i g.val a,hU g ha,?_⟩
  rw [m.equivariant_forward,hg]

variable {m₁ : ActualWeightedChosenPivotOverlap w i j v u r s x y}
  {m₂ : ActualWeightedChosenPivotOverlap w j k u b s t y z}
  {m₃ : ActualWeightedChosenPivotOverlap w i k v b r t x z}

theorem ActualWeightedCoherentTriple.middle_open_invariant (C : ActualWeightedCoherentTriple m₁ m₂ m₃) :
    IsOpen (m₁.map '' C.neighborhood) ∧ y ∈ m₁.map '' C.neighborhood ∧
      m₁.map '' C.neighborhood ⊆ m₂.map.source ∧
      ∀ h : actualWeightedAffineStabilizer w j y,
        MapsTo (residualScale w j h.val) (m₁.map '' C.neighborhood) (m₁.map '' C.neighborhood) := by
  refine ⟨m₁.map.isOpen_image_of_subset_source C.isOpen_neighborhood
    (fun _ ha => (C.in_common ha).1.1),⟨x,C.center_mem,m₁.target_point_eq⟩,?_,
    chosenImage_invariant m₁ C.invariant⟩
  rintro _ ⟨a,ha,rfl⟩
  exact (C.in_common ha).1.2

theorem ActualWeightedCoherentTriple.target_open_invariant (C : ActualWeightedCoherentTriple m₁ m₂ m₃) :
    IsOpen (m₃.map '' C.neighborhood) ∧ z ∈ m₃.map '' C.neighborhood ∧
      ∀ h : actualWeightedAffineStabilizer w k z,
        MapsTo (residualScale w k h.val) (m₃.map '' C.neighborhood) (m₃.map '' C.neighborhood) :=
  ⟨m₃.map.isOpen_image_of_subset_source C.isOpen_neighborhood
    (fun _ ha => (C.in_common ha).2),⟨x,C.center_mem,m₃.target_point_eq⟩,
    chosenImage_invariant m₃ C.invariant⟩

theorem ActualWeightedCoherentTriple.target_images_equal (C : ActualWeightedCoherentTriple m₁ m₂ m₃) :
    (m₂.map ∘ m₁.map) '' C.neighborhood = m₃.map '' C.neighborhood := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨a,ha,rfl⟩
    have h := C.target_open_invariant.2.2 C.phase (mem_image_of_mem m₃.map ha)
    rwa [C.comparison a ha] at h
  · intro q hq
    obtain ⟨a,ha,he⟩ := C.target_open_invariant.2.2 C.phase⁻¹ hq
    refine ⟨a,ha,?_⟩
    change m₂.map (m₁.map a) = q
    rw [← C.comparison a ha,he]
    letI := residualAction w k
    letI : SMul (Residual w k) (Transverse k) := (residualAction w k).toSMul
    change C.phase.val • (C.phase.val⁻¹ • q) = q
    exact smul_inv_smul C.phase.val q

#print axioms actualWeightedChosen_stabilizer_transport_comp
#print axioms actualWeightedCoherentTriple_exists
#print axioms ActualWeightedCoherentTriple.middle_open_invariant
#print axioms ActualWeightedCoherentTriple.target_open_invariant
#print axioms ActualWeightedCoherentTriple.target_images_equal

end CannasHarness.Chapter24ActualWeightedCoherentTriple
