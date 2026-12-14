import CannasHarness.Chapter30ActualAnchoredBandOverlapGauge

/-! Restrict the same actual anchored joint chart, including
the native base chart, to an exact saturated base restriction.
The formulas are the existing whole chart formulas on a
smaller original open, not coordinates on a replacement band. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2050000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

variable {ι G E F H V M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M] [ContinuousConstSMul G M]
  [TopologicalSpace G] [ChartedSpace V G]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
  (P : BookActualMomentBandHomeo μ hInv c r)
  (a : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local notation "Y" => (BookActualClockCoordinates ι)
local notation "C" => (bookActualClockOpens (BookActualClockCoordinates ι) r)
local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "Qa" => (BookPhysicalMomentQuotient μ hInv (c+a.val))
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "pa" => (bookBandOrbitClass G : La → Qa)
local notation "ra" => (bookActualAnchoredPhysicalBandReadoutHomeo P a)
local notation "ρa" => (bookActualAnchoredOrbitBandReadoutHomeo P a)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IQ" => 𝓘(ℝ,H×Y)
local notation "IP" => (ModelWithCorners.prod IV IH)
local notation "IHC" => (ModelWithCorners.prod IH IY)
local notation "IPH" => (ModelWithCorners.prod IP IY)
local instance bookRestrictedPhaseReferenceProduct :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local instance bookRestrictedPhaseFixedPhysicalProduct
    [ChartedSpace F (BookPhysicalMomentFibre μ hInv (c+a.val))] :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv (c+a.val) × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv (c+a.val))
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local instance bookRestrictedPhaseFixedOrbitProduct
    [ChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+a.val))] :
    ChartedSpace (H × BookActualClockCoordinates ι)
      (BookPhysicalMomentQuotient μ hInv (c+a.val) × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+a.val))
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

variable (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,BookActualClockCoordinates ι) ∞ μ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ.continuous)
variable (hF : ContMDiff 𝓘(ℝ,F×BookActualClockCoordinates ι) 𝓘(ℝ,E) ∞
    (bookActualPhysicalBandAmbient P))
variable (hB : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞
    (fun z : ↥(bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ.continuous) =>
      (P.physical.symm z).1))

include hF hB in
/-- True restricted native coordinates on prescribed original
opens with verified membership. The forward physical formula
is exactly the whole anchored map at the same coordinates. -/
theorem book_actual_native_anchored_phase_restriction (x : La) :
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    ∀ A : BookActualFixedNativePrincipalAtlas (E:=F) (H:=H) (V:=V) (X:=La) G,
      let S := A.sectionAt x
      ∀ (B : Opens Qa) (O : Opens Q_U) (W : Opens U) (hBS : B≤S.base),
        (∀ q : Q_U, q∈O ↔ (ρa q).1∈B) →
        (∀ u : U, u∈W ↔ pa ((ra u).1)∈B) →
        ∃ (J : Diffeomorph IPH IE ((G×B)×C) W ∞)
          (Qd : Diffeomorph IQ IHC O (B×C) ∞),
          (∀ w : (G×B)×C, (J w).val =
            (ra).symm (w.1.1 • S.lift (Opens.inclusion hBS w.1.2),w.2)) ∧
          (∀ q : O, ((Qd q).1.val,(Qd q).2) = ρa q.val) ∧
          (∀ w : (G×B)×C, ρa (p_U (J w).val) = (w.1.2.val,w.2)) ∧
          ∀ w : (G×B)×C, μ (J w).val.val = c+w.2.val := by
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  intro A S B O W hBS hO hW
  let R₀ := bookActualNativeAnchoredPhysicalBandReadout P a hμ hF hB
  let Q₀ := bookActualNativeAnchoredOrbitBandReadout (H:=H) P a
  let N := bookNativeOrbitPreimage G B
  let R := bookNativeOpenProductReadoutRestriction R₀ W N hW
  let Qd := bookNativeOpenProductReadoutRestriction Q₀ O B hO
  let d : Diffeomorph IP IF (G×B) N ∞ :=
    S.restrictedPhaseDiffeomorph A.free A.smoothAction A.smoothClass (A.smoothPhase x) hBS
  let J : Diffeomorph IPH IE ((G×B)×C) W ∞ :=
    (d.prodCongr (Diffeomorph.refl IY (↥C) ∞)).trans R.symm
  refine ⟨J,Qd,fun _ => rfl,fun q => Prod.eta (Q₀ q.val),?_,?_⟩
  · intro w
    have hw : (ra) (J w).val = (w.1.1 • S.lift (Opens.inclusion hBS w.1.2),w.2) :=
      (ra).apply_symm_apply _
    rw [book_actual_anchored_band_readout_class P a (J w).val]
    exact Prod.ext ((congrArg (fun s : La×C => pa s.1) hw).trans
      ((book_actual_fixed_orbit_class_smul G w.1.1 (S.lift (Opens.inclusion hBS w.1.2))).trans
        (S.projection (Opens.inclusion hBS w.1.2)))) (congrArg (Prod.snd : La×C → C) hw)
  · intro w
    exact P.clock ((bookActualBandLayerHomeo P a).symm
      (w.1.1 • S.lift (Opens.inclusion hBS w.1.2))) w.2

end Cannas.ActualBookNearbyFree
