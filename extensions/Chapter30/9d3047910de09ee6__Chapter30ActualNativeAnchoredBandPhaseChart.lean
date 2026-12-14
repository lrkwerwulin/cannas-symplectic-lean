import CannasHarness.Chapter30ActualAnchoredPhaseTrueOpens

/-! A true joint principal coordinate window from one actual
fixed principal section on the same physical band and literal
native quotient. The exact signs and physical anchor are kept. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2150000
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
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)
local notation "Qa" => (BookPhysicalMomentQuotient μ hInv (c+a.val))
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "pa" => (bookBandOrbitClass G : La → Qa)
local notation "e₀" => (bookActualBandLayerHomeo P a)
local notation "d₀" => (bookActualBandLayerOrbitHomeo P a)
local notation "ef" => (bookActualAnchoredPhysicalBandReadoutHomeo P a)
local notation "eq" => (bookActualAnchoredOrbitBandReadoutHomeo P a)
local notation "H₁" => (bookActualMomentBandOrbitProduct P : Q_U ≃ₜ (Q₀×C))
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IQ" => 𝓘(ℝ,H×Y)
local notation "IP" => (ModelWithCorners.prod IV IH)
local notation "IHC" => (ModelWithCorners.prod IH IY)
local notation "IPH" => (ModelWithCorners.prod IP IY)
local instance bookAnchoredChartReferenceProduct :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local instance bookAnchoredChartFixedPhysicalProduct
    [ChartedSpace F (BookPhysicalMomentFibre μ hInv (c+a.val))] :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv (c+a.val) × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv (c+a.val))
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local instance bookAnchoredChartFixedOrbitProduct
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
    (fun b : ↥(bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ.continuous) =>
      (P.physical.symm b).1))

include hF hB in
/-- One true native principal chart, anchored at the exact
chosen fixed-level section. The base is the actual literal
joint quotient open; the positive left action, physical clock,
anchor and original section are retained literally. -/
theorem book_actual_native_anchored_band_phase_chart (x : La) :
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    ∀ B : BookActualFixedNativePrincipalAtlas (E:=F) (H:=H) (V:=V) (X:=La) G,
      let S := B.sectionAt x
      let V_U := bookActualAnchoredPhaseBase P a S
      let W_U := bookActualAnchoredPhasePhysicalOpen P a S hμ.continuous
      let x₀ := bookActualAnchoredPhaseFixedPoint P a S hμ.continuous
      ∃ (J : Diffeomorph IPH IE ((G×S.base)×C) W_U ∞)
        (Qd : Diffeomorph IQ IHC V_U (S.base×C) ∞),
        (∀ w : (G×S.base)×C, (J w).val = (ef).symm (w.1.1 • S.lift w.1.2,w.2)) ∧
        (∀ u : W_U, J.symm u = ((S.phase B.free (x₀ u),S.baseReadout (x₀ u)),((ef) u.val).2)) ∧
        (∀ w : (G×S.base)×C,
          Qd (bookActualAnchoredPhaseProjection P a S hμ.continuous (J w)) = (w.1.2,w.2)) ∧
        (∀ q : V_U, ((Qd q).1.val,(Qd q).2) = (eq) q.val) ∧
        (∀ w : (G×S.base)×C, μ (J w).val.val = c+w.2.val) ∧
        (∀ (g : G) (w : (G×S.base)×C), (J ((g*w.1.1,w.1.2),w.2)).val =
          @SMul.smul G U₀ (inferInstance : SMul G U₀) g (J w).val) ∧
        (∀ w : G×S.base, (J (w,a)).val = bookActualBandLayerIncl a (w.1 • S.lift w.2)) ∧
        ∀ q : S.base, ∀ t : C,
          (J (((1:G),q),t)).val =
            bookActualNativeJointBandSection P (bookActualAnchoredPhaseReferenceBase P a S)
              (bookActualAnchoredPhaseReferenceSection P a S) (Qd.symm (q,t)) := by
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  intro B
  let S := B.sectionAt x
  let VP := bookActualAnchoredPhaseBase P a S
  let WP := bookActualAnchoredPhasePhysicalOpen P a S hμ.continuous
  let ePhys := bookActualNativeAnchoredPhysicalBandReadout P a hμ hF hB
  let Q := bookActualNativeAnchoredOrbitBandReadout (H:=H) P a
  let hWP (u : U) : u∈WP ↔ (ePhys u).1∈S.saturation :=
    book_actual_anchored_phase_physical_open_iff P a S hμ.continuous u
  let hVP (q : Q_U) : q∈VP ↔ (Q q).1∈S.base :=
    book_actual_anchored_phase_base_iff P a S q
  let R := bookNativeOpenProductReadoutRestriction ePhys WP S.saturation hWP
  let Qd := bookNativeOpenProductReadoutRestriction Q VP S.base hVP
  let dp : Diffeomorph IP IF (G×S.base) S.saturation ∞ :=
    S.restrictedPhaseDiffeomorph B.free B.smoothAction B.smoothClass (B.smoothPhase x) le_rfl
  let J : Diffeomorph IPH IE ((G×S.base)×C) WP ∞ :=
    (dp.prodCongr (Diffeomorph.refl IY (↥C) ∞)).trans R.symm
  refine ⟨J,Qd,fun _ => rfl,fun _ => rfl,?_,fun q => Prod.eta (Q q.val),?_,?_,?_,?_⟩
  · intro w
    have hv : (ef) (J w).val = (w.1.1 • S.lift w.1.2,w.2) :=
      (ef).apply_symm_apply _
    have hq : (eq) (p_U (J w).val) = (w.1.2.val,w.2) := by
      rw [book_actual_anchored_band_readout_class P a (J w).val]
      exact Prod.ext ((congrArg (fun s : La×C => pa s.1) hv).trans
        ((book_actual_fixed_orbit_class_smul G w.1.1 (S.lift w.1.2)).trans
          (S.projection w.1.2))) (congrArg (Prod.snd : La×C → C) hv)
    exact Prod.ext (Subtype.ext (congrArg (Prod.fst : Qa×C → Qa) hq))
      (congrArg (Prod.snd : Qa×C → C) hq)
  · intro w
    exact P.clock ((e₀).symm (w.1.1 • S.lift w.1.2)) w.2
  · intro g w
    change (ef).symm ((g*w.1.1) • S.lift w.1.2,w.2) = g • (ef).symm (w.1.1 • S.lift w.1.2,w.2)
    rw [mul_smul]
    exact book_actual_anchored_band_write_equivariant P a g (w.1.1 • S.lift w.1.2) w.2
  · intro w
    have h := book_actual_anchored_physical_band_readout_anchor P a (w.1 • S.lift w.2)
    exact (congrArg (ef).symm h).symm.trans ((ef).symm_apply_apply _)
  · intro q t
    let b := Qd.symm (q,t)
    have hb : H₁ b.val = ((d₀).symm q.val,t) := by
      change H₁ ((H₁).symm ((d₀).symm q.val,t)) = _
      exact (H₁).apply_symm_apply _
    let v : bookActualAnchoredPhaseReferenceBase P a S := ⟨(H₁ b.val).1,b.property⟩
    have hv : (⟨(d₀) v.val,v.property⟩ : S.base) = q :=
      Subtype.ext ((congrArg (fun s : Q₀×C => (d₀) s.1) hb).trans ((d₀).apply_symm_apply q.val))
    have ht : (H₁ b.val).2 = t := congrArg (Prod.snd : Q₀×C → C) hb
    change P.physical ((e₀).symm ((1:G) • S.lift q),t) =
      P.physical ((e₀).symm (S.lift ⟨(d₀) v.val,v.property⟩),(H₁ b.val).2)
    rw [one_smul,hv,ht]

end Cannas.ActualBookNearbyFree
