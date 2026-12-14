import CannasHarness.Chapter30ActualNativeAnchoredPhaseRestriction

/-! The exact native overlap of two independently anchored
phase charts of the same physical band. Gauge change affects
only phase and anchor base coordinates, not the physical point,
its original orbit class, or the real clock. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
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
  (a b : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local notation "Y" => (BookActualClockCoordinates ι)
local notation "C" => (bookActualClockOpens (BookActualClockCoordinates ι) r)
local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "Lb" => (BookPhysicalMomentFibre μ hInv (c+b.val))
local notation "Qa" => (BookPhysicalMomentQuotient μ hInv (c+a.val))
local notation "Qb" => (BookPhysicalMomentQuotient μ hInv (c+b.val))
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "pa" => (bookBandOrbitClass G : La → Qa)
local notation "pb" => (bookBandOrbitClass G : Lb → Qb)
local notation "ra" => (bookActualAnchoredPhysicalBandReadoutHomeo P a)
local notation "rb" => (bookActualAnchoredPhysicalBandReadoutHomeo P b)
local notation "ρa" => (bookActualAnchoredOrbitBandReadoutHomeo P a)
local notation "ρb" => (bookActualAnchoredOrbitBandReadoutHomeo P b)
local notation "IE" => 𝓘(ℝ,E)
local notation "IH" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IQ" => 𝓘(ℝ,H×Y)
local notation "IP" => (ModelWithCorners.prod IV IH)
local notation "IHC" => (ModelWithCorners.prod IH IY)
local notation "IPH" => (ModelWithCorners.prod IP IY)
local instance bookTwoAnchorReferenceProduct :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

variable (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,BookActualClockCoordinates ι) ∞ μ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ.continuous)
variable (hF : ContMDiff 𝓘(ℝ,F×BookActualClockCoordinates ι) 𝓘(ℝ,E) ∞
    (bookActualPhysicalBandAmbient P))
variable (hB : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞
    (fun z : ↥(bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ.continuous) =>
      (P.physical.symm z).1))

include hF hB in
/-- Two independently chosen true fixed-level principal sections
give native transitions on the whole exact common saturation.
The phase transition and its inverse use the actual transported
anchor sections, with no dependence on the running clock. -/
theorem book_actual_native_two_anchored_band_phase_overlap (x : La) (y : Lb) :
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedLevelAtlas (F:=F) b P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) b P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    ∀ (A : BookActualFixedNativePrincipalAtlas (E:=F) (H:=H) (V:=V) (X:=La) G)
      (B : BookActualFixedNativePrincipalAtlas (E:=F) (H:=H) (V:=V) (X:=Lb) G),
      let S := A.sectionAt x
      let T := B.sectionAt y
      let Ua := bookActualPhaseAnchorOverlapBase P a b S T
      let Ub := bookActualPhaseAnchorOverlapBase P b a T S
      let O := bookActualPhaseAnchorOverlapOrbit P a b S T
      let W := bookActualPhaseAnchorOverlapPhysical P a b S T hμ.continuous
      let pW : W → O := fun u => ⟨p_U u.val,u.property⟩
      let σa := bookActualPhaseAnchorOverlapBaseMap P a b S T
      let σb := bookActualPhaseAnchorOverlapBaseMap P b a T S
      let τa := bookActualPhaseAnchorOverlapGauge P a b S T B.free
      let τb := bookActualPhaseAnchorOverlapGauge P b a T S A.free
      ∃ (Ja : Diffeomorph IPH IE ((G×Ua)×C) W ∞)
        (Jb : Diffeomorph IPH IE ((G×Ub)×C) W ∞)
        (Da : Diffeomorph IQ IHC O (Ua×C) ∞)
        (Db : Diffeomorph IQ IHC O (Ub×C) ∞),
        let ψ := Ja.trans Jb.symm
        let φ := Da.symm.trans Db
        (∀ w : (G×Ua)×C, ψ w = ((w.1.1*τa w.1.2,σa w.1.2),w.2)) ∧
        (∀ w : (G×Ub)×C, ψ.symm w = ((w.1.1*τb w.1.2,σb w.1.2),w.2)) ∧
        (∀ q : Ua×C, φ q = (σa q.1,q.2)) ∧
        (∀ q : Ub×C, φ.symm q = (σb q.1,q.2)) ∧
        (∀ w : (G×Ua)×C, Jb (ψ w) = Ja w ∧ μ (Ja w).val.val = c+w.2.val) ∧
        (∀ w : (G×Ua)×C, Da (pW (Ja w)) = (w.1.2,w.2) ∧
          Db (pW (Ja w)) = (σa w.1.2,w.2)) ∧
        (∀ w : (G×Ua)×C, (Ja w).val = (ra).symm
          (w.1.1 • S.lift (Opens.inclusion (book_actual_phase_anchor_overlap_base_le P a b S T) w.1.2),w.2)) ∧
        (∀ w : (G×Ub)×C, (Jb w).val = (rb).symm
          (w.1.1 • T.lift (Opens.inclusion (book_actual_phase_anchor_overlap_base_le P b a T S) w.1.2),w.2)) ∧
        ContMDiff IH IV ∞ τa ∧ ContMDiff IH IV ∞ τb ∧
        ∀ q : Ua, τa q * τb (σa q) = 1 := by
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedLevelAtlas (F:=F) b P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) b P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  intro A B
  let S := A.sectionAt x
  let T := B.sectionAt y
  let Ua := bookActualPhaseAnchorOverlapBase P a b S T
  let Ub := bookActualPhaseAnchorOverlapBase P b a T S
  let O := bookActualPhaseAnchorOverlapOrbit P a b S T
  let W := bookActualPhaseAnchorOverlapPhysical P a b S T hμ.continuous
  let pW : W → O := fun u => ⟨p_U u.val,u.property⟩
  let σa := bookActualPhaseAnchorOverlapBaseMap P a b S T
  let σb := bookActualPhaseAnchorOverlapBaseMap P b a T S
  let τa := bookActualPhaseAnchorOverlapGauge P a b S T B.free
  let τb := bookActualPhaseAnchorOverlapGauge P b a T S A.free
  have hOb (q : Q_U) : q∈O ↔ (ρb q).1∈Ub := by
    change q∈bookActualPhaseAnchorOverlapOrbit P a b S T ↔ _
    rw [← book_actual_phase_anchor_overlap_orbit_swap P a b S T]
    exact book_actual_phase_anchor_overlap_orbit_iff P b a T S q
  have hWb (u : U) : u∈W ↔ pb ((rb u).1)∈Ub := by
    change u∈bookActualPhaseAnchorOverlapPhysical P a b S T hμ.continuous ↔ _
    rw [← book_actual_phase_anchor_overlap_physical_swap P a b S T hμ.continuous]
    exact book_actual_phase_anchor_overlap_physical_iff P b a T S hμ.continuous u
  obtain ⟨Ja,Da,hJa,hDa,hPa,hClock⟩ :=
    book_actual_native_anchored_phase_restriction P a hμ hF hB x A Ua O W
      (book_actual_phase_anchor_overlap_base_le P a b S T)
      (book_actual_phase_anchor_overlap_orbit_iff P a b S T)
      (book_actual_phase_anchor_overlap_physical_iff P a b S T hμ.continuous)
  obtain ⟨Jb,Db,hJb,hDb,_,_⟩ :=
    book_actual_native_anchored_phase_restriction P b hμ hF hB y B Ub O W
      (book_actual_phase_anchor_overlap_base_le P b a T S) hOb hWb
  let ψ := Ja.trans Jb.symm
  let φ := Da.symm.trans Db
  have hψ (w : (G×Ua)×C) : ψ w = ((w.1.1*τa w.1.2,σa w.1.2),w.2) := by
    let w' : (G×Ub)×C := ((w.1.1*τa w.1.2,σa w.1.2),w.2)
    apply Jb.injective
    change Jb (Jb.symm (Ja w)) = Jb w'
    refine (Jb.apply_symm_apply _).trans (Subtype.ext ?_)
    exact (hJa w).trans ((book_actual_phase_anchor_same_write P a b S T B.free w.1.1 w.1.2 w.2).symm.trans
      (hJb w').symm)
  have hψ' (w : (G×Ub)×C) : ψ.symm w = ((w.1.1*τb w.1.2,σb w.1.2),w.2) := by
    let w' : (G×Ua)×C := ((w.1.1*τb w.1.2,σb w.1.2),w.2)
    apply Ja.injective
    change Ja (Ja.symm (Jb w)) = Ja w'
    refine (Ja.apply_symm_apply _).trans (Subtype.ext ?_)
    exact (hJb w).trans ((book_actual_phase_anchor_same_write P b a T S A.free w.1.1 w.1.2 w.2).symm.trans
      (hJa w').symm)
  have hφ (q : Ua×C) : φ q = (σa q.1,q.2) := by
    let u := Da.symm q
    have hq : Da u = q := Da.apply_symm_apply q
    have ha : ρa u.val = (q.1.val,q.2) := by rw [← hDa u,hq]
    have hb := hDb u
    rw [book_actual_phase_anchor_readout_orbit P a b u.val,ha] at hb
    exact Prod.ext (Subtype.ext (congrArg (Prod.fst : Qb×C → Qb) hb))
      (congrArg (Prod.snd : Qb×C → C) hb)
  have hφ' (q : Ub×C) : φ.symm q = (σb q.1,q.2) := by
    apply φ.injective
    change φ (φ.symm q) = φ (σb q.1,q.2)
    have hr : (σa (σb q.1),q.2) = q :=
      Prod.ext (book_actual_phase_anchor_base_map_reverse P b a T S q.1) rfl
    exact (φ.apply_symm_apply q).trans (hr.symm.trans (hφ (σb q.1,q.2)).symm)
  have haClass (w : (G×Ua)×C) : Da (pW (Ja w)) = (w.1.2,w.2) := by
    have hp := (hDa (pW (Ja w))).trans (hPa w)
    exact Prod.ext (Subtype.ext (congrArg (Prod.fst : Qa×C → Qa) hp))
      (congrArg (Prod.snd : Qa×C → C) hp)
  have hτa : ContMDiff IH IV ∞ τa := by
    have hin : ContMDiff IH IPH ∞ (fun q : Ua => (((1:G),q),a)) :=
      (contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const
    have hout : ContMDiff IPH IV ∞ (fun w : (G×Ub)×C => w.1.1) :=
      contMDiff_fst.comp contMDiff_fst
    have hEq : (fun q : Ua => (ψ (((1:G),q),a)).1.1) = τa := by
      funext q
      rw [hψ]
      exact one_mul _
    rw [← hEq]
    exact hout.comp (ψ.contMDiff.comp hin)
  have hτb : ContMDiff IH IV ∞ τb := by
    have hin : ContMDiff IH IPH ∞ (fun q : Ub => (((1:G),q),b)) :=
      (contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const
    have hout : ContMDiff IPH IV ∞ (fun w : (G×Ua)×C => w.1.1) :=
      contMDiff_fst.comp contMDiff_fst
    have hEq : (fun q : Ub => (ψ.symm (((1:G),q),b)).1.1) = τb := by
      funext q
      rw [hψ']
      exact one_mul _
    rw [← hEq]
    exact hout.comp (ψ.symm.contMDiff.comp hin)
  refine ⟨Ja,Jb,Da,Db,hψ,hψ',hφ,hφ',fun w => ⟨Jb.apply_symm_apply (Ja w),hClock w⟩,
    ?_,hJa,hJb,hτa,hτb,?_⟩
  · intro w
    refine ⟨haClass w,?_⟩
    have hp : φ (Da (pW (Ja w))) = Db (pW (Ja w)) := by
      change Db (Da.symm (Da (pW (Ja w)))) = _
      rw [Da.symm_apply_apply]
    rw [← hp,haClass,hφ]
  · intro q
    have h := ψ.symm_apply_apply (((1:G),q),a)
    rw [hψ, hψ', one_mul] at h
    exact congrArg (fun w : (G×Ua)×C => w.1.1) h

end Cannas.ActualBookNearbyFree
