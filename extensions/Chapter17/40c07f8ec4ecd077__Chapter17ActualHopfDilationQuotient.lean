import CannasHarness.Chapter17ActualHopfDilationPolar
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Normed.Group.AddCircle

/-! The true orbit quotient of the printed complex dilation, identified
topologically by its literal log-radius and unit-direction coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 165000
set_option synthInstance.maxHeartbeats 23000

noncomputable section
open Set Function Topology

namespace CannasHarness.Ch17ActualHopf

def hopfDilationSetoid : Setoid HopfPuncture where
  r x y := ∃ n : ℤ, hopfDilation n x = y
  iseqv := ⟨fun z => ⟨0,hopfDilation_zero z⟩,by
    rintro x y ⟨n,h⟩
    refine ⟨-n,?_⟩
    rw [← h,← hopfDilation_add,neg_add_cancel,hopfDilation_zero],by
    rintro x y z ⟨n,h⟩ ⟨m,k⟩
    exact ⟨m+n,by rw [hopfDilation_add,h,k]⟩⟩

abbrev ActualHopfSurface := Quotient hopfDilationSetoid
abbrev HopfUnitCircle := AddCircle (1:ℝ)

def hopfProjection : HopfPuncture → ActualHopfSurface := @Quotient.mk' HopfPuncture hopfDilationSetoid

theorem hopfProjection_surjective : Surjective hopfProjection :=
  @Quotient.mk'_surjective HopfPuncture hopfDilationSetoid

theorem hopfProjection_eq_iff (x y : HopfPuncture) :
    hopfProjection x = hopfProjection y ↔ ∃ n : ℤ, hopfDilation n x = y :=
  ⟨fun h => @Quotient.exact HopfPuncture hopfDilationSetoid x y h,
    fun h => @Quotient.sound HopfPuncture hopfDilationSetoid x y h⟩

theorem hopfProjection_period (n : ℤ) (z : HopfPuncture) :
    hopfProjection (hopfDilation n z) = hopfProjection z :=
  ((hopfProjection_eq_iff z (hopfDilation n z)).2 ⟨n,rfl⟩).symm

theorem hopfProjection_isQuotientMap : IsQuotientMap hopfProjection :=
  isQuotientMap_quotient_mk'

theorem hopfUnitCircle_eq_iff (u v : ℝ) :
    (u : HopfUnitCircle) = (v : HopfUnitCircle) ↔ ∃ n : ℤ, u + (n:ℝ) = v := by
  constructor
  · intro h
    have h0 : ((v-u : ℝ) : HopfUnitCircle) = 0 := by
      rw [AddCircle.coe_sub,h,sub_self]
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).1 h0
    have hn' : (n:ℝ) = v-u := by simpa [zsmul_eq_mul] using hn
    exact ⟨n,by linarith only [hn']⟩
  · rintro ⟨n,rfl⟩
    have h0 : ((n:ℝ) : HopfUnitCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1:ℝ)).2 ⟨n,by simp [zsmul_eq_mul]⟩
    rw [AddCircle.coe_add,h0,add_zero]

def hopfPolarModulo (z : HopfPuncture) : HopfUnitCircle × HopfUnitSphere :=
  ((hopfLogRadius z : HopfUnitCircle),hopfUnitDirection z)

theorem hopfPolarModulo_eq_iff (x y : HopfPuncture) :
    hopfPolarModulo x = hopfPolarModulo y ↔ ∃ n : ℤ, hopfDilation n x = y := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := (hopfUnitCircle_eq_iff (hopfLogRadius x) (hopfLogRadius y)).1 (congrArg Prod.fst h)
    refine ⟨n,hopfPolarHomeomorph.injective ?_⟩
    rw [hopfPolarHomeomorph_original_dilation]
    have hs : hopfUnitDirection x = hopfUnitDirection y :=
      congrArg (fun p : HopfUnitCircle × HopfUnitSphere => p.2) h
    exact Prod.ext hn hs
  · rintro ⟨n,rfl⟩
    apply Prod.ext
    · change (hopfLogRadius x : HopfUnitCircle) = (hopfLogRadius (hopfDilation n x) : HopfUnitCircle)
      exact (hopfUnitCircle_eq_iff _ _).2 ⟨n,(hopfDilation_logRadius n x).symm⟩
    · exact (hopfDilation_direction n x).symm

theorem hopfPolarModulo_isOpenQuotientMap : IsOpenQuotientMap hopfPolarModulo := by
  have h : IsOpenQuotientMap (fun r : ℝ => (r : HopfUnitCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  have hp := h.prodMap (IsOpenQuotientMap.id (X := HopfUnitSphere))
  exact ⟨hp.surjective.comp hopfPolarHomeomorph.surjective,
    hp.continuous.comp hopfPolarHomeomorph.continuous,
    hp.isOpenMap.comp hopfPolarHomeomorph.isOpenMap⟩

def hopfSurfacePolarReadout : ActualHopfSurface → HopfUnitCircle × HopfUnitSphere :=
  Quotient.lift hopfPolarModulo (fun _ _ h => (hopfPolarModulo_eq_iff _ _).2 h)

theorem hopfSurfacePolarReadout_projection (z : HopfPuncture) :
    hopfSurfacePolarReadout (hopfProjection z) = hopfPolarModulo z := rfl

theorem hopfSurfacePolarReadout_bijective : Bijective hopfSurfacePolarReadout := by
  constructor
  · rintro ⟨x⟩ ⟨y⟩ h
    exact Quotient.sound ((hopfPolarModulo_eq_iff x y).1 h)
  · intro p
    obtain ⟨z,hz⟩ := hopfPolarModulo_isOpenQuotientMap.surjective p
    exact ⟨hopfProjection z,hz⟩

theorem hopfSurfacePolarReadout_continuous : Continuous hopfSurfacePolarReadout :=
  hopfProjection_isQuotientMap.continuous_iff.2 hopfPolarModulo_isOpenQuotientMap.continuous

theorem hopfSurfacePolarReadout_isOpenMap : IsOpenMap hopfSurfacePolarReadout := by
  intro U hU
  have hV : IsOpen (hopfProjection ⁻¹' U) := hopfProjection_isQuotientMap.continuous.isOpen_preimage U hU
  have he : hopfPolarModulo '' (hopfProjection ⁻¹' U) = hopfSurfacePolarReadout '' U := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hopfProjection z,hz,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨z,rfl⟩ := hopfProjection_surjective w
      exact ⟨z,hw,rfl⟩
  rw [← he]
  exact hopfPolarModulo_isOpenQuotientMap.isOpenMap _ hV

def hopfSurfaceHomeomorph : ActualHopfSurface ≃ₜ (HopfUnitCircle × HopfUnitSphere) :=
  (Equiv.ofBijective hopfSurfacePolarReadout hopfSurfacePolarReadout_bijective).toHomeomorphOfContinuousOpen
    hopfSurfacePolarReadout_continuous hopfSurfacePolarReadout_isOpenMap

theorem hopfSurfaceHomeomorph_projection (z : HopfPuncture) :
    hopfSurfaceHomeomorph (hopfProjection z) =
      ((hopfLogRadius z : HopfUnitCircle),hopfUnitDirection z) := rfl

theorem hopfProjection_isOpenQuotientMap : IsOpenQuotientMap hopfProjection := by
  refine ⟨hopfProjection_surjective,hopfProjection_isQuotientMap.continuous,?_⟩
  have h : hopfProjection = hopfSurfaceHomeomorph.symm ∘ hopfPolarModulo := by
    funext z
    exact (hopfSurfaceHomeomorph.symm_apply_apply (hopfProjection z)).symm
  rw [h]
  exact hopfSurfaceHomeomorph.symm.isOpenMap.comp hopfPolarModulo_isOpenQuotientMap.isOpenMap

theorem hopfSurface_compactSpace : CompactSpace ActualHopfSurface := by
  letI : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
  letI : CompactSpace HopfUnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : HopfComplexTwo) 1)
  exact hopfSurfaceHomeomorph.symm.compactSpace

theorem hopfSurface_t2Space : T2Space ActualHopfSurface :=
  hopfSurfaceHomeomorph.symm.t2Space

theorem hopfSurface_secondCountableTopology : SecondCountableTopology ActualHopfSurface :=
  hopfProjection_isQuotientMap.secondCountableTopology hopfProjection_isOpenQuotientMap.isOpenMap

#print axioms hopfProjection_eq_iff
#print axioms hopfUnitCircle_eq_iff
#print axioms hopfPolarModulo_eq_iff
#print axioms hopfSurfaceHomeomorph_projection
#print axioms hopfProjection_isOpenQuotientMap
#print axioms hopfSurface_compactSpace
#print axioms hopfSurface_t2Space
#print axioms hopfSurface_secondCountableTopology

end CannasHarness.Ch17ActualHopf
