import CannasHarness.Chapter30NativeOpenProductReadoutRestriction

/-! The actual physical and orbit readouts of the already
accepted band, based at one given physical clock. All models
remain the same; neither the band nor a new quotient is built. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1620000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

variable {ι G M : Type*} [Fintype ι] [Group G] [TopologicalSpace M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable (P : BookActualMomentBandHomeo μ hInv c r)
  (a : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local notation "Y" => (BookActualClockCoordinates ι)
local notation "C" => (bookActualClockOpens (BookActualClockCoordinates ι) r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)
local notation "Qa" => (BookPhysicalMomentQuotient μ hInv (c+a.val))
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p₀" => (bookBandOrbitClass G : L₀ → Q₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "pa" => (bookBandOrbitClass G : La → Qa)
local notation "e₀" => (bookActualBandLayerHomeo P a)
local notation "d₀" => (bookActualBandLayerOrbitHomeo P a)

/-- Read out the same physical comparison at the chosen actual
anchor, without supposing P is the identity at zero. -/
def bookActualAnchoredPhysicalBandReadoutHomeo : U₀ ≃ₜ (La×C) :=
  (P.physical.symm : U₀ ≃ₜ (L₀×C)).trans ((e₀).prodCongr (Homeomorph.refl C))

theorem book_actual_anchored_physical_band_readout_anchor (z : La) :
    bookActualAnchoredPhysicalBandReadoutHomeo P a (bookActualBandLayerIncl a z) = (z,a) := by
  change ((e₀) (P.physical.symm (bookActualBandLayerIncl a z)).1,
    (P.physical.symm (bookActualBandLayerIncl a z)).2) = (z,a)
  exact Prod.ext ((e₀).apply_symm_apply z) (book_actual_band_layer_inverse_clock P a z)

section Orbit
variable [ContinuousConstSMul G M]
local notation "H₁" => (bookActualMomentBandOrbitProduct P : Q_U ≃ₜ (Q₀×C))

/-- The exact old literal orbit quotient product, read through
the anchor's actual quotient homeomorphism. -/
def bookActualAnchoredOrbitBandReadoutHomeo : Q_U ≃ₜ (Qa×C) :=
  (H₁).trans ((d₀).prodCongr (Homeomorph.refl C))

/-- The anchored readouts commute on the actual representative,
including its real clock. -/
theorem book_actual_anchored_band_readout_class (b : U₀) :
    let x := bookActualAnchoredPhysicalBandReadoutHomeo P a b
    bookActualAnchoredOrbitBandReadoutHomeo P a (p_U b) = (pa x.1,x.2) := by
  let x := P.physical.symm b
  have hP : P.physical x = b := P.physical.apply_symm_apply b
  have h := book_actual_moment_band_product_repr P x.1 x.2
  change (H₁) (p_U (P.physical x)) = (p₀ x.1,x.2) at h
  have hr : H₁ (p_U b) = (p₀ x.1,x.2) :=
    (congrArg (fun u : U₀ => H₁ (p_U u)) hP).symm.trans h
  change ((d₀) ((H₁ (p_U b)).1),(H₁ (p_U b)).2) = (pa ((e₀) x.1),x.2)
  exact congrArg (fun q : Q₀×C => ((d₀) q.1,q.2)) hr

theorem book_actual_anchored_orbit_band_readout_anchor (q : Qa) :
    bookActualAnchoredOrbitBandReadoutHomeo P a (bookActualNativeJointOrbitLayerIncl P a q) = (q,a) := by
  have hc : H₁ (bookActualNativeJointOrbitLayerIncl P a q) = ((d₀).symm q,a) := by
    change H₁ ((H₁).symm ((d₀).symm q,a)) = _
    exact (H₁).apply_symm_apply _
  change ((d₀) ((H₁ (bookActualNativeJointOrbitLayerIncl P a q)).1),
    (H₁ (bookActualNativeJointOrbitLayerIncl P a q)).2) = (q,a)
  rw [hc]
  exact Prod.ext ((d₀).apply_symm_apply q) rfl
end Orbit

section PhysicalSmooth
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E M]
  [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IFC" => (ModelWithCorners.prod IF IY)
local notation "IN" => 𝓘(ℝ,F×Y)
local instance bookAnchoredReferencePhysicalProduct :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local instance bookAnchoredPhysicalProduct
    [ChartedSpace F (BookPhysicalMomentFibre μ hInv (c+a.val))] :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv (c+a.val) × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv (c+a.val))
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

variable (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,BookActualClockCoordinates ι) ∞ μ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ.continuous)
variable (hF : ContMDiff 𝓘(ℝ,F×BookActualClockCoordinates ι) 𝓘(ℝ,E) ∞
    (bookActualPhysicalBandAmbient P))
variable (hB : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞
    (fun b : ↥(bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ.continuous) =>
      (P.physical.symm b).1))

include hF hB in
/-- Both native directions of the actual anchored physical
readout use the existing whole-band native map and the old
genuine individual-level diffeomorphism. -/
def bookActualNativeAnchoredPhysicalBandReadout :
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    Diffeomorph IE IFC U (La×C) ∞ := by
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  let d := bookActualExactNativePhysicalBandDiffeomorph P hμ hF hB
  let e := bookActualTransportedLevelDiffeomorph (F:=F) a P
  let f : L₀×C → La×C := fun q => (e q.1,q.2)
  let g : La×C → L₀×C := fun q => (e.symm q.1,q.2)
  have hf : ContMDiff IN IFC ∞ f := by
    rw [modelWithCornersSelf_prod]
    exact (e.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hg : ContMDiff IFC IN ∞ g := by
    rw [modelWithCornersSelf_prod]
    exact (e.symm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact ⟨(bookActualAnchoredPhysicalBandReadoutHomeo P a).toEquiv,
    hf.comp d.symm.contMDiff,d.contMDiff.comp hg⟩

theorem book_actual_native_anchored_physical_band_same_homeo :
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    (bookActualNativeAnchoredPhysicalBandReadout P a hμ hF hB).toHomeomorph =
      (bookActualAnchoredPhysicalBandReadoutHomeo P a : U ≃ₜ (La×C)) :=
  rfl

end PhysicalSmooth

section QuotientSmooth
variable [ContinuousConstSMul G M]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
local notation "IH" => 𝓘(ℝ,H)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IHC" => (ModelWithCorners.prod IH IY)
local notation "IQ" => 𝓘(ℝ,H×Y)
local instance bookAnchoredReferenceOrbitProduct :
    ChartedSpace (H × BookActualClockCoordinates ι)
      (BookPhysicalMomentQuotient μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace H (BookPhysicalMomentQuotient μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local instance bookAnchoredOrbitProduct
    [ChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+a.val))] :
    ChartedSpace (H × BookActualClockCoordinates ι)
      (BookPhysicalMomentQuotient μ hInv (c+a.val) × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+a.val))
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

/-- Native anchored quotient readout, on the exact #655 native
literal band quotient and exact individual native quotient. -/
def bookActualNativeAnchoredOrbitBandReadout :
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    Diffeomorph IQ IHC Q_U (Qa×C) ∞ := by
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  let d := bookActualNativeJointOrbitBandDiffeomorph (H:=H) P
  let e := bookActualTransportedFixedOrbitDiffeomorph (H:=H) a P
  let f : Q₀×C → Qa×C := fun q => (e q.1,q.2)
  let g : Qa×C → Q₀×C := fun q => (e.symm q.1,q.2)
  have hf : ContMDiff IQ IHC ∞ f := by
    rw [modelWithCornersSelf_prod]
    exact (e.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hg : ContMDiff IHC IQ ∞ g := by
    rw [modelWithCornersSelf_prod]
    exact (e.symm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact ⟨(bookActualAnchoredOrbitBandReadoutHomeo P a).toEquiv,
    hf.comp d.contMDiff,d.symm.contMDiff.comp hg⟩

theorem book_actual_native_anchored_orbit_band_same_homeo :
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    (bookActualNativeAnchoredOrbitBandReadout (H:=H) P a).toHomeomorph =
      bookActualAnchoredOrbitBandReadoutHomeo P a :=
  rfl

end QuotientSmooth
end Cannas.ActualBookNearbyFree
