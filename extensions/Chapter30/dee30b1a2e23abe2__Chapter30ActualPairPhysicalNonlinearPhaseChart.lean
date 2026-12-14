import CannasHarness.Chapter30ActualPairNormalNativePhaseChart

/-! Actual ambient phase-coordinate refinement of the #767 signed
normal chart. Construct the same original open in U×U; prove the
same two actual physical leg maps and the literal zero equation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped Bundle ContDiff Manifold
namespace BookActualNativeFiniteAnchoredPhaseCover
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
  {P : BookActualMomentBandHomeo μ hInv c r}
  {a : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv (c+a.val))]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+a.val))]
  [ChartedSpace (H × BookActualClockCoordinates ι)
    (BookBandOrbitQuotient G (BookActualPhysicalBandCarrier μ hInv c r))]
variable {B : BookActualFixedNativePrincipalAtlas (E:=F) (H:=H) (V:=V)
    (X:=BookPhysicalMomentFibre μ hInv (c+a.val)) G}
  {hμ : Continuous μ}
  (A : BookActualNativeFiniteAnchoredPhaseCover (E:=E) P a B hμ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ)
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "O" => (fun x : La => bookActualAnchoredPhaseBase P a (B.sectionAt x))
local notation "W" => (fun x : La => bookActualAnchoredPhasePhysicalOpen P a (B.sectionAt x) hμ)
local notation "S" => (A.literalFibrePairWindow)
local notation "E_Q" => (H × BookActualClockCoordinates ι)
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IQ" => 𝓘(ℝ,H×BookActualClockCoordinates ι)
local notation "IG" => (ModelWithCorners.prod IV IV)
local notation "IA" => 𝓘(ℝ,V×E)
local notation "IR" => (ModelWithCorners.prod IQ IG)
local notation "IJ" => (ModelWithCorners.prod IQ IV)
variable (j : ↥A.centers)
local notation "Qj" => (A.chart j)
local notation "L" => (BookActualBandLiteralFibrePair (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "IU₂" => (ModelWithCorners.prod IE IE)
local notation "IN" => (ModelWithCorners.prod IR IQ)
variable (q : bookActualAnchoredPhaseBase P a (B.sectionAt j.val))
local notation "Cq" => (bookActualPairCommonQuotientSource (X:=E_Q) (O j.val) q)
local notation "Tq" => (bookActualPairCommonQuotientTarget (X:=E_Q) (O j.val) q)
local notation "subC" => (book_actual_pair_common_quotient_source_le (X:=E_Q) (O j.val) q)

local notation "Pq" => (A.literalBandPairStraightPhysicalOpen j q)
local notation "Nq" => (bookActualPairNormalOpen (G:=G) Tq)
local notation "κ" => (bookActualPairCommonQuotientDiffeomorph (X:=E_Q) (O j.val) q)
local notation "qS" => (A.literalBandPairStraightBase j q)
local notation "gS" => (A.literalBandPairStraightPhase j q)

local notation "Aq" => (A.literalBandPairStraightAmbientOpen j q)
local notation "Dq" => (A.literalBandPairStraightAmbientDiffeomorph j q)
variable [IsManifold 𝓘(ℝ,H×BookActualClockCoordinates ι) ∞
  (BookBandOrbitQuotient G (BookActualPhysicalBandCarrier μ hInv c r))]

variable (g₁ g₂ : G)
local notation "Sφ" => (bookActualPairNormalPhaseSource (V:=V) Tq g₁ g₂)
local notation "Tφ" => (bookActualPairNormalPhaseTarget (V:=V) Tq g₁ g₂)
local notation "N₀" => ((E_Q×(G×G))×E_Q)
local notation "χ₁" => (chartAt V g₁)
local notation "χ₂" => (chartAt V g₂)

/-- Genuine shrink in the ORIGINAL U×U, not merely a source
in a new total space. The witness retains actual Aq membership
and membership in the restricted phase domain after Dq. -/
def literalBandPairPhysicalPhaseOpen : Opens (U×U) := by
  let f : Aq → N₀ := fun w => (Dq w).val
  let s : Set (U×U) := { w | ∃ h : w∈Aq, f ⟨w,h⟩ ∈ Sφ }
  have hf : Continuous f := continuous_subtype_val.comp (Dq).continuous
  have he : (Subtype.val : Aq → U×U) '' (f ⁻¹' (Sφ : Set N₀)) = s := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.property,hv⟩
    · rintro ⟨hw,hm⟩
      exact ⟨⟨w,hw⟩,hm,rfl⟩
  have ho := (Aq).isOpen.isOpenMap_subtype_val (f ⁻¹' (Sφ : Set N₀)) ((Sφ).isOpen.preimage hf)
  exact ⟨s,he ▸ ho⟩

local notation "Uφ" => (A.literalBandPairPhysicalPhaseOpen j q g₁ g₂)
theorem literal_band_pair_physical_phase_open_mem (w : U×U) :
    w ∈ Uφ ↔ ∃ h : w∈Aq, (Dq ⟨w,h⟩).val∈Sφ := Iff.rfl

/-- The original point in the unchanged #767 open. -/
def literalBandPairPhysicalPhaseIntoAmbient (w : Uφ) : Aq :=
  ⟨w.val,((A.literal_band_pair_physical_phase_open_mem j q g₁ g₂ w.val).mp w.property).choose⟩

local notation "iφ" => (A.literalBandPairPhysicalPhaseIntoAmbient j q g₁ g₂)

def literalBandPairPhysicalPhaseReadToModel (w : Uφ) : Sφ :=
  ⟨(Dq (iφ w)).val,
    ((A.literal_band_pair_physical_phase_open_mem j q g₁ g₂ w.val).mp w.property).choose_spec⟩

def literalBandPairPhysicalPhaseWriteFromModel (w : Sφ) : Uφ := by
  let v : Nq := ⟨w.val,book_actual_pair_normal_phase_source_le (V:=V) Tq g₁ g₂ w.property⟩
  let u := (Dq).symm v
  have hv : (Dq u).val = w.val := congrArg Subtype.val ((Dq).apply_symm_apply v)
  exact ⟨u.val, (A.literal_band_pair_physical_phase_open_mem j q g₁ g₂ u.val).mpr
    ⟨u.property, hv.symm ▸ w.property⟩⟩

local notation "rdφ" => (A.literalBandPairPhysicalPhaseReadToModel j q g₁ g₂)
local notation "wrφ" => (A.literalBandPairPhysicalPhaseWriteFromModel j q g₁ g₂)

theorem literal_band_pair_physical_phase_read_left_inverse : LeftInverse wrφ rdφ := by
  intro w
  apply Subtype.ext
  exact congrArg (fun v : Aq => v.val) ((Dq).symm_apply_apply (iφ w))

theorem literal_band_pair_physical_phase_read_right_inverse : RightInverse wrφ rdφ := by
  intro w
  apply Subtype.ext
  let v : Nq := ⟨w.val,book_actual_pair_normal_phase_source_le (V:=V) Tq g₁ g₂ w.property⟩
  exact congrArg (fun u : Nq => u.val) ((Dq).apply_symm_apply v)

/-- First restrict the actual original Dq to the specified true
phase source, with both directions on inherited native opens. -/
def literalBandPairPhysicalPhaseOriginalRestriction : Diffeomorph IU₂ IN Uφ Sφ ∞ := by
  have hi : ContMDiff IU₂ IU₂ ∞ iφ :=
    (ContMDiff.subtypeVal_comp_iff Aq iφ).mp contMDiff_subtype_val
  have hv : ContMDiff IN IN ∞ (Subtype.val : Nq → N₀) := contMDiff_subtype_val
  have hf : ContMDiff IU₂ IN ∞ rdφ :=
    (ContMDiff.subtypeVal_comp_iff Sφ rdφ).mp (hv.comp ((Dq).contMDiff.comp hi))
  let v (w : Sφ) : Nq := ⟨w.val,book_actual_pair_normal_phase_source_le (V:=V) Tq g₁ g₂ w.property⟩
  have hs : ContMDiff IN IN ∞ v := (ContMDiff.subtypeVal_comp_iff Nq v).mp contMDiff_subtype_val
  have hu : ContMDiff IU₂ IU₂ ∞ (Subtype.val : Aq → U×U) := contMDiff_subtype_val
  have hb : ContMDiff IN IU₂ ∞ wrφ :=
    (ContMDiff.subtypeVal_comp_iff Uφ wrφ).mp (hu.comp ((Dq).symm.contMDiff.comp hs))
  exact ⟨⟨rdφ,wrφ,A.literal_band_pair_physical_phase_read_left_inverse j q g₁ g₂,
    A.literal_band_pair_physical_phase_read_right_inverse j q g₁ g₂⟩,hf,hb⟩

variable [IsManifold 𝓘(ℝ,V) ∞ G]

/-- Actual nonlinear physical ambient chart: two real phase
coordinates and the exact same base and signed normal slots. -/
def literalBandPairPhysicalNonlinearPhaseDiffeomorph : Diffeomorph IU₂ IN Uφ Tφ ∞ :=
  (A.literalBandPairPhysicalPhaseOriginalRestriction j q g₁ g₂).trans
    (bookActualPairNormalPhaseDiffeomorph (V:=V) Tq g₁ g₂)

local notation "Dφ" => (A.literalBandPairPhysicalNonlinearPhaseDiffeomorph j q g₁ g₂)

/-- Literal physical readout, including the same two existing
stock phases, now seen in their own actual centered charts. -/
theorem literal_band_pair_physical_nonlinear_phase_forward (w : Uφ) :
    let u₁ : Pq := ⟨w.val.1,(iφ w).property.1⟩
    let u₂ : Pq := ⟨w.val.2,(iφ w).property.2⟩
    let x := chartAt E_Q q.val (p_U w.val.1)
    let y := chartAt E_Q q.val (p_U w.val.2)
    (Dφ w).val = ((x,(χ₁ (gS u₁),χ₂ (gS u₂))),y-x) := rfl

/-- The inverse writes both true physical points at the two
decoded original quotient coordinates and the actual phase
chart inverse values, not at the coordinate vectors themselves. -/
theorem literal_band_pair_physical_nonlinear_phase_inverse (w : Tφ) :
    let h := (book_actual_pair_normal_phase_target_mem (V:=V) Tq g₁ g₂ w.val).mp w.property
    let x : Tq := ⟨w.val.1.1,h.1⟩
    let y : Tq := ⟨w.val.1.1+w.val.2,h.2.1⟩
    let a := (χ₁).symm w.val.1.2.1
    let b := (χ₂).symm w.val.1.2.2
    ((Dφ).symm w).val =
      (A.literalBandStockWrite j (A.literalBandPairStraightWriteCoordinates j q (x,a)),
        A.literalBandStockWrite j (A.literalBandPairStraightWriteCoordinates j q (y,b))) := rfl

theorem literal_band_pair_physical_nonlinear_phase_zero_iff (w : Uφ) :
    (Dφ w).val.2 = 0 ↔ p_U w.val.1 = p_U w.val.2 :=
  A.literal_band_pair_straight_normal_zero_iff j q (iφ w)

/-- This exact nonlinear ambient chart still reads the actual
OLD original equal-projection pair with last coordinate zero.
No intrinsic chart is assumed or constructed in this theorem. -/
theorem literal_band_pair_physical_nonlinear_phase_on_original (z : L) (hz : z.val∈Uφ) :
    let w : Uφ := ⟨z.val,hz⟩
    let u₁ : Pq := ⟨z.val.1,(iφ w).property.1⟩
    let u₂ : Pq := ⟨z.val.2,(iφ w).property.2⟩
    (Dφ w).val =
      ((chartAt E_Q q.val (p_U z.val.1),(χ₁ (gS u₁),χ₂ (gS u₂))),0) := by
  dsimp only
  rw [A.literal_band_pair_physical_nonlinear_phase_forward j q g₁ g₂ ⟨z.val,hz⟩,z.property,sub_self]

omit [IsManifold 𝓘(ℝ,V) ∞ G] in
/-- Cover all ORIGINAL pairs. The two chart centers are the
literal phases of the same actual action-pair representatives. -/
theorem literal_band_pair_physical_phase_open_covers_original_pair (z : L) :
    ∃ (k : ↥A.centers) (b : O k.val) (a₁ a₂ : G) (w : A.literalBandPairStraightAmbientOpen k b),
      w.val = z.val ∧
      a₁ = (A.literalBandPairStraightAmbientDiffeomorph k b w).val.1.2.1 ∧
      a₂ = (A.literalBandPairStraightAmbientDiffeomorph k b w).val.1.2.2 ∧
      z.val ∈ A.literalBandPairPhysicalPhaseOpen k b a₁ a₂ := by
  obtain ⟨k,b,w,hw,_⟩ := A.literal_band_pair_straight_chart_at_every_original_pair z
  let p := A.literalBandPairStraightAmbientDiffeomorph k b w
  let a₁ : G := p.val.1.2.1
  let a₂ : G := p.val.1.2.2
  refine ⟨k,b,a₁,a₂,w,hw,rfl,rfl,?_⟩
  rw [← hw]
  apply (A.literal_band_pair_physical_phase_open_mem k b a₁ a₂ w.val).mpr
  refine ⟨w.property,?_⟩
  exact (book_actual_pair_normal_phase_source_mem (V:=V) _ a₁ a₂ p.val).mpr
    ⟨p.property.1,p.property.2,mem_chart_source V a₁,mem_chart_source V a₂⟩

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
