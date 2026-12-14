import CannasHarness.Chapter30ActualNativeAnchoredBandPhaseChart

/-! From the proven finite family on one actual proper level
to a finite family on the entire literal original band.
The same index covers an entire original reference orbit at
every clock; there is no assumption of a cover of the band. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1880000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

section ExactOpens
variable {ι G M : Type*} [Fintype ι] [Group G] [TopologicalSpace M]
  [MulAction G M] [ContinuousConstSMul G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable (P : BookActualMomentBandHomeo μ hInv c r)
  (a : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "Qa" => (BookPhysicalMomentQuotient μ hInv (c+a.val))
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [ChartedSpace F (BookPhysicalMomentFibre μ hInv (c+a.val))]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+a.val))]
variable {x : BookPhysicalMomentFibre μ hInv (c+a.val)}
  (S : BookActualCenteredOrbitSection (E:=F) (H:=H) G x)
  (hμ : Continuous μ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ)
local notation "W" => (bookActualAnchoredPhasePhysicalOpen P a S hμ)
local notation "V" => (bookActualAnchoredPhaseBase P a S)

/-- The physical open projects *onto* the specified original
quotient open, not merely into some set of base coordinates. -/
theorem book_actual_anchored_phase_physical_image :
    (p_U : U → Q_U) '' (W : Set U) = (V : Set Q_U) := by
  ext q
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact hu
  · intro hq
    obtain ⟨u,rfl⟩ := book_band_orbit_class_surjective (Y:=U₀) G q
    exact ⟨u,hq,rfl⟩

/-- The exact open intersects the actual anchor layer in the
original fixed-section saturation, with the same topology. -/
theorem book_actual_anchored_phase_layer_physical_mem (z : La) :
    (bookActualBandLayerIncl a z : U) ∈ W ↔ z ∈ S.saturation := by
  rw [book_actual_anchored_phase_physical_open_iff P a S hμ]
  rw [book_actual_anchored_physical_band_readout_anchor P a z]

theorem book_actual_anchored_phase_layer_orbit_mem (q : Qa) :
    bookActualNativeJointOrbitLayerIncl P a q ∈ V ↔ q ∈ S.base := by
  rw [book_actual_anchored_phase_base_iff P a S,
    book_actual_anchored_orbit_band_readout_anchor P a q]

end ExactOpens

section ProperBand

variable {ι G E F H M V : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M] [T2Space M]
  [TopologicalSpace G] [ChartedSpace V G] [CompactSpace G]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
  (P : BookActualMomentBandHomeo μ hInv c r)
  (a : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local notation "Y" => (BookActualClockCoordinates ι)
local notation "C" => (bookActualClockOpens (BookActualClockCoordinates ι) r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)
local notation "Qa" => (BookPhysicalMomentQuotient μ hInv (c+a.val))
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "pa" => (bookBandOrbitClass G : La → Qa)
local notation "ea" => (bookActualBandLayerHomeo P a)
local notation "ra" => (bookActualAnchoredPhysicalBandReadoutHomeo P a)
local instance bookActualAnchorFiniteSaturationProduct :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

variable (m : BookActualClockCoordinates ι ≃L[ℝ] V)
  (Ω : BookNativeTwoForm E M)
  (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=BookPhysicalMomentFibre μ hInv c))
  (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
  {α : ι → BookPhysicalMomentFibre μ hInv c → F →L[ℝ] ℝ}
  {κ : ι → BookNativeTwoForm F (BookPhysicalMomentFibre μ hInv c)}
  (K : BookActualSignedCouplingEval P Ω
    (bookNativeTwoPullback (E:=F) (F:=E) (Subtype.val : BookPhysicalMomentFibre μ hInv c → M) Ω) α κ)
  (hMul : ContMDiff ((𝓘(ℝ,V)).prod 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞ (fun b : G×G => b.1*b.2))
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) D.smoothMoment.continuous)

/-- The existing proper fixed-level finite subcover lifts to
both whole literal spaces on the same already-specified band.
For each original reference orbit, one and the same selected
anchor chart works at all clocks and all left translates. -/
theorem book_actual_proper_same_anchor_finite_band_saturation (hProper : IsProperMap μ) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
    let W := fun x : La => bookActualAnchoredPhasePhysicalOpen P a (B.sectionAt x) D.smoothMoment.continuous
    let O := fun x : La => bookActualAnchoredPhaseBase P a (B.sectionAt x)
    ∃ I : Finset La, (∀ z : La, ∃ x ∈ I, z∈(B.stockAt x).source) ∧
      (∀ q : Qa, ∃ x ∈ I, q∈(B.stockAt x).baseSet) ∧
      (∀ u : U, ∃ x ∈ I, u∈W x) ∧
      (∀ q : Q_U, ∃ x ∈ I, q∈O x) ∧
      ∀ z : L₀, ∃ x ∈ I, ∀ (g : G) (t : C),
        (P.physical (g • z,t) : U) ∈ W x ∧ p_U (P.physical (g • z,t)) ∈ O x := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
  let W := fun x : La => bookActualAnchoredPhasePhysicalOpen P a (B.sectionAt x) D.smoothMoment.continuous
  let O := fun x : La => bookActualAnchoredPhaseBase P a (B.sectionAt x)
  obtain ⟨I,hFixed,hFixedQuot⟩ :=
    book_actual_transported_native_principal_finite_subcover P a m Ω A₀ D K hMul hProper
  have hAllClock (z : L₀) : ∃ x ∈ I, ∀ (g : G) (t : C),
      (P.physical (g • z,t) : U) ∈ W x ∧ p_U (P.physical (g • z,t)) ∈ O x := by
    obtain ⟨x,hx,hz⟩ := hFixed (ea z)
    let S := B.sectionAt x
    have hs : pa (ea z) ∈ S.base := hz
    refine ⟨x,hx,?_⟩
    intro g t
    let u : U := P.physical (g • z,t)
    have hr : ((ra) u).1 = g • ea z := by
      change ea (P.physical.symm (P.physical (g • z,t))).1 = g • ea z
      rw [P.physical.symm_apply_apply]
      exact book_actual_band_layer_homeo_equivariant P a g z
    have hS : ((ra) u).1 ∈ S.saturation := by
      change pa ((ra u).1)∈S.base
      rw [hr,book_actual_fixed_orbit_class_smul]
      exact hs
    have hu : u∈W x :=
      (book_actual_anchored_phase_physical_open_iff P a S D.smoothMoment.continuous u).mpr hS
    exact ⟨hu,hu⟩
  have hBand (u : U) : ∃ x ∈ I, u∈W x := by
    let z := P.physical.symm u
    obtain ⟨x,hx,hxt⟩ := hAllClock z.1
    have he : (P.physical ((1:G) • z.1,z.2) : U) = u := by
      rw [one_smul]
      exact P.physical.apply_symm_apply u
    exact ⟨x,hx,Eq.mp (congrArg (fun v : U => v ∈ W x) he) (hxt 1 z.2).1⟩
  refine ⟨I,hFixed,hFixedQuot,hBand,?_,hAllClock⟩
  intro q
  have hSurj : Function.Surjective p_U := book_band_orbit_class_surjective G
  obtain ⟨u,rfl⟩ := hSurj q
  obtain ⟨x,hx,hu⟩ := hBand u
  exact ⟨x,hx,hu⟩

end ProperBand
end Cannas.ActualBookNearbyFree
