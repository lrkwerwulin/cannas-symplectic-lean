import CannasHarness.CodexAIGCChapter29NativeHirzebruchOneFibers

/-! Homeomorphism between the actual degree-one symplectic quotient
and the incidence locus, with its genuine projective subspace
topology. Compactness and Hausdorffness are proved on these objects. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

open Set Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology

private def hirzOneFixedHopfScale (n : ℕ) (g : Circle) :
    ReebUnitSphere n ≃ₜ ReebUnitSphere n where
  toFun := hopfCircleScale n g
  invFun := hopfCircleScale n g⁻¹
  left_inv p := by rw [← hopfCircleScale_mul,inv_mul_cancel,hopfCircleScale_one]
  right_inv p := by rw [← hopfCircleScale_mul,mul_inv_cancel,hopfCircleScale_one]
  continuous_toFun := (hopfCircleScale_continuous n).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (hopfCircleScale_continuous n).comp (continuous_const.prodMk continuous_id)

private theorem hirzOneHopfOpenQuotient (n : ℕ) : IsOpenQuotientMap (hopfProjectivization n) := by
  let π := hopfProjectivization n
  refine ⟨(hopfProjection_isQuotientMap n).surjective,hopfProjection_continuous n,?_⟩
  intro s hs
  apply (hopfProjection_isQuotientMap n).isCoinducing.isOpen_preimage.mp
  have he : π ⁻¹' (π '' s) = ⋃ g : Circle, (hirzOneFixedHopfScale n g) '' s := by
    ext y
    constructor
    · rintro ⟨x,hx,hxy⟩
      obtain ⟨g,hg⟩ := (hopfProjection_eq_iff_circleOrbit n x y).1 hxy
      exact mem_iUnion.mpr ⟨g,x,hx,hg⟩
    · intro h
      obtain ⟨g,x,hx,hxy⟩ := mem_iUnion.mp h
      exact ⟨x,hx,by
        change hopfProjectivization n x = hopfProjectivization n y
        rw [← hxy]
        exact (hopfCircleScale_projects n g x).symm⟩
  change IsOpen (π ⁻¹' (π '' s))
  rw [he]
  exact isOpen_iUnion (fun g ↦ (hirzOneFixedHopfScale n g).isOpenMap _ hs)

theorem hirzOneHopfProjective_t2 (n : ℕ) : T2Space (HopfProjective n) := by
  let S := ReebUnitSphere n
  let π := hopfProjectivization n
  let f : Circle × S → S × S := fun z ↦ (z.2,hopfCircleScale n z.1 z.2)
  have hf : Continuous f := continuous_snd.prodMk (hopfCircleScale_continuous n)
  have hc : IsClosed (Set.range f) := (isCompact_range hf).isClosed
  have hr : Prod.map π π ⁻¹' (Set.diagonal (HopfProjective n)) = Set.range f := by
    ext ⟨x,y⟩
    change (π x = π y) ↔ _
    rw [hopfProjection_eq_iff_circleOrbit]
    constructor
    · rintro ⟨g,h⟩
      exact ⟨(g,x),Prod.ext rfl h⟩
    · rintro ⟨⟨g,z⟩,h⟩
      have e : z = x := congrArg Prod.fst h
      exact ⟨g,e ▸ congrArg Prod.snd h⟩
  apply t2_iff_isClosed_diagonal.mpr
  have hp := ((hirzOneHopfOpenQuotient n).prodMap (hirzOneHopfOpenQuotient n)).isQuotientMap
  exact hp.isClosed_preimage.mp (hr ▸ hc)

def hirzOneLevelToIncidence (z : HirzLevel 1) : HirzOneIncidence :=
  hirzOneSphereToIncidence (hirzLevelSpheresHomeomorph 1 z)

theorem hirzOneLevelToIncidence_fiber_iff (z w : HirzLevel 1) :
    hirzOrbitRel 1 z w ↔ hirzOneLevelToIncidence z = hirzOneLevelToIncidence w :=
  (hirzLevelSpheres_orbit_iff 1 z w).trans (hirzOneSphereToIncidence_fiber_iff _ _)

theorem hirzOneLevelToIncidence_isQuotientMap : IsQuotientMap hirzOneLevelToIncidence := by
  haveI : CompactSpace (HirzLevel 1) :=
    Function.Surjective.compactSpace (hirzLevelSpheresHomeomorph 1).symm.continuous
      (hirzLevelSpheresHomeomorph 1).symm.surjective
  haveI : T2Space (HopfProjective 1) := hirzOneHopfProjective_t2 1
  haveI : T2Space (HopfProjective 2) := hirzOneHopfProjective_t2 2
  have h : Continuous hirzOneLevelToIncidence :=
    hirzOneSphereToIncidence_continuous.comp (hirzLevelSpheresHomeomorph 1).continuous
  exact h.isClosedMap.isQuotientMap h
    (hirzOneSphereToIncidence_surjective.comp (hirzLevelSpheresHomeomorph 1).surjective)

/-- The quotient from the actual Hamiltonian construction is
homeomorphic to the explicit blow-up incidence carrier. -/
def hirzOneIncidenceHomeomorph : HirzQuotient 1 ≃ₜ HirzOneIncidence := by
  let f : C(HirzLevel 1,HirzOneIncidence) :=
    ⟨hirzOneLevelToIncidence,hirzOneLevelToIncidence_isQuotientMap.continuous⟩
  have hf : IsQuotientMap f := hirzOneLevelToIncidence_isQuotientMap
  exact (Homeomorph.Quotient.congrRight (r' := Setoid.ker (⇑f))
    hirzOneLevelToIncidence_fiber_iff).trans (hf.homeomorph (f := f))

theorem hirzOneIncidenceHomeomorph_class (z : HirzLevel 1) :
    hirzOneIncidenceHomeomorph (Quotient.mk (hirzOrbitRel 1) z) = hirzOneLevelToIncidence z := rfl

end CannasHarness.Delzant.Ch29Hirzebruch
