import CannasHarness.Chapter30ActualPairStraightAmbientZero

/-! The differentiated data live on the actual smaller chart opens.
The original projection jet is not an assumed split, and the
base-chart jet comes from the same actual restricted chartAt. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace Filter
open scoped Bundle ContDiff Manifold

private theorem true_open_model_inclusion_jet {F H M : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ F H) (S : Opens M) (z : S) :
    HasMFDerivAt I I (Subtype.val : S → M) z (ContinuousLinearMap.id ℝ F) := by
  have hc : extChartAt I z z = extChartAt I z.val z.val := rfl
  have hh : I.symm (extChartAt I z z) = chartAt H z.val z.val := by
    rw [hc]
    exact I.left_inv (chartAt H z.val z.val)
  have ht : Filter.Tendsto I.symm (𝓝 (extChartAt I z z)) (𝓝 (chartAt H z.val z.val)) := by
    rw [← hh]
    exact I.continuousAt_symm
  have ha := (S.chartAt_subtype_val_symm_eventuallyEq (H:=H) (x:=z)).comp_tendsto ht
  have he : writtenInExtChartAt I I z (Subtype.val : S → M) =ᶠ[𝓝 (extChartAt I z z)]
      writtenInExtChartAt I I z.val (id : M → M) := by
    exact ha.symm.mono fun _ hx => congrArg (fun v : M => extChartAt I z.val v) hx
  refine ⟨continuous_subtype_val.continuousAt,?_⟩
  have h : HasFDerivWithinAt (writtenInExtChartAt I I z.val (id : M → M))
      (ContinuousLinearMap.id ℝ F) (Set.range I) (extChartAt I z z) := by
    rw [hc]
    exact (hasMFDerivAt_id (I:=I) z.val).2
  exact h.congr_of_eventuallyEq (he.filter_mono nhdsWithin_le_nhds) he.eq_of_nhds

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

/-- The real smaller base projection is smooth, by the already
existing native readout and the actual common chart inverse. -/
theorem literal_band_pair_straight_restricted_base_smooth : ContMDiff IE IQ ∞ qS := by
  let f := A.literalBandPairStraightLegRead j q
  let e := κ
  have hf : ContMDiff IE IJ ∞ f := A.literal_band_pair_straight_leg_read_smooth j q
  have h₁ : ContMDiff IE IQ ∞ (fun u : Pq => (f u).1) := contMDiff_fst.comp hf
  have hk : ContMDiff IE IQ ∞ (fun u : Pq => e.symm (f u).1) := e.symm.contMDiff.comp h₁
  have he : (fun u : Pq => e.symm (f u).1) = qS :=
    funext fun u => e.symm_apply_apply (qS u)
  exact he ▸ hk

/-- Smoothness of the actual p_U at the original ambient physical
point, proved by the genuine open shrink, not assumed in this jet. -/
theorem literal_band_pair_straight_original_projection_smooth_at (u : Pq) :
    ContMDiffAt IE IQ ∞ (fun v : U => p_U v) u.val := by
  have hC : ContMDiff IQ IQ ∞ (Subtype.val : Cq → Q_U) := contMDiff_subtype_val
  have hp : ContMDiff IE IQ ∞ (fun v : Pq => p_U v.val) :=
    hC.comp (A.literal_band_pair_straight_restricted_base_smooth j q)
  exact (contMDiffAt_subtype_iff (I:=IE) (I':=IQ) (x:=u) (f:=fun v : U => p_U v)).mp (hp u)

omit [IsManifold 𝓘(ℝ,H×BookActualClockCoordinates ι) ∞
  (BookBandOrbitQuotient G (BookActualPhysicalBandCarrier μ hInv c r))] in
/-- The derivative of the literal ambient first readout on the
original product open is the actual first tangent projection. -/
theorem literal_band_pair_straight_first_ambient_read_jet (w : Aq) :
    HasMFDerivAt IU₂ IE (fun z : Aq => z.val.1) w (ContinuousLinearMap.fst ℝ E E) := by
  have hι : HasMFDerivAt IU₂ IU₂ (Subtype.val : Aq → U×U) w
      (ContinuousLinearMap.id ℝ (E×E)) := true_open_model_inclusion_jet IU₂ Aq w
  have h₁ : HasMFDerivAt IU₂ IE (Prod.fst : U×U → U) w.val
      (ContinuousLinearMap.fst ℝ E E) := hasMFDerivAt_fst w.val
  exact (h₁.comp w hι).congr_mfderiv (ContinuousLinearMap.comp_id _)

omit [IsManifold 𝓘(ℝ,H×BookActualClockCoordinates ι) ∞
  (BookBandOrbitQuotient G (BookActualPhysicalBandCarrier μ hInv c r))] in
/-- The same for the second genuine ambient point, with no new
product atlas on the original physical source. -/
theorem literal_band_pair_straight_second_ambient_read_jet (w : Aq) :
    HasMFDerivAt IU₂ IE (fun z : Aq => z.val.2) w (ContinuousLinearMap.snd ℝ E E) := by
  have hι : HasMFDerivAt IU₂ IU₂ (Subtype.val : Aq → U×U) w
      (ContinuousLinearMap.id ℝ (E×E)) := true_open_model_inclusion_jet IU₂ Aq w
  have h₂ : HasMFDerivAt IU₂ IE (Prod.snd : U×U → U) w.val
      (ContinuousLinearMap.snd ℝ E E) := hasMFDerivAt_snd w.val
  exact (h₂.comp w hι).congr_mfderiv (ContinuousLinearMap.comp_id _)

/-- The actual original quotient chart derivative, on the actual
quotient atlas, taken at a point of its restricted chart domain. -/
def literalBandPairStraightQuotientChartJet (b : Cq) : E_Q →L[ℝ] E_Q :=
  mfderiv IQ IQ (chartAt E_Q q.val : Q_U → E_Q) b.val

local notation "Kq" => (A.literalBandPairStraightQuotientChartJet j q)

theorem literal_band_pair_straight_quotient_chart_has_jet (b : Cq) :
    HasMFDerivAt IQ IQ (chartAt E_Q q.val : Q_U → E_Q) b.val (Kq b) := by
  have hb : b.val∈(chartAt E_Q q.val).source := b.property.1
  exact (((contMDiffOn_chart (I:=IQ) (n:=∞) (x:=q.val)).contMDiffAt
    ((chartAt E_Q q.val).open_source.mem_nhds hb)).mdifferentiableAt (by simp)).hasMFDerivAt

/-- The original ambient chart jet is the same actual chart jet as
that of the shrunken native diffeomorphism, since both genuine open
inclusions have the identity jet. -/
theorem literal_band_pair_straight_quotient_chart_jet_restrict (b : Cq) :
    Kq b = mfderiv IQ IQ κ b := by
  let e := κ
  let qc : Cq → Q_U := Subtype.val
  let xc : Tq → E_Q := Subtype.val
  have hiQ : HasMFDerivAt IQ IQ qc b (ContinuousLinearMap.id ℝ E_Q) :=
    book_hasMFDerivAt_native_open_subtype_val Cq b
  have hiX : HasMFDerivAt IQ IQ xc (e b) (ContinuousLinearMap.id ℝ E_Q) :=
    book_hasMFDerivAt_native_open_subtype_val Tq (e b)
  have h₁ := ((A.literal_band_pair_straight_quotient_chart_has_jet j q b).comp b hiQ).mfderiv
  have hs : HasMFDerivAt IQ IQ e b (mfderiv IQ IQ e b) :=
    (e.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have h₂ := (hiX.comp b hs).mfderiv
  have he : (chartAt E_Q q.val : Q_U → E_Q) ∘ qc = xc ∘ e :=
    funext fun p => (book_actual_pair_common_quotient_diffeomorph_forward (X:=E_Q) (O j.val) q p).symm
  let K : E_Q →L[ℝ] E_Q := Kq b
  let J : E_Q →L[ℝ] E_Q := mfderiv IQ IQ e b
  have hA : (mfderiv IQ IQ ((chartAt E_Q q.val : Q_U → E_Q) ∘ qc) b : E_Q→L[ℝ]E_Q) =
      K.comp (ContinuousLinearMap.id ℝ E_Q) := h₁
  have hB : (mfderiv IQ IQ (xc ∘ e) b : E_Q→L[ℝ]E_Q) =
      (ContinuousLinearMap.id ℝ E_Q).comp J := h₂
  rw [he] at hA
  exact (ContinuousLinearMap.comp_id K).symm.trans
    (hA.symm.trans (hB.trans (ContinuousLinearMap.id_comp J)))

/-- Use the actual inverse jet at the matching chart value, never an
assumed inverse for the ambient readout. -/
theorem literal_band_pair_straight_quotient_chart_jet_inverse (b : Cq) :
    ∃ J : E_Q →L[ℝ] E_Q, J.comp (Kq b) = ContinuousLinearMap.id ℝ E_Q ∧
      (Kq b).comp J = ContinuousLinearMap.id ℝ E_Q := by
  let e := κ
  refine ⟨mfderiv IQ IQ e.symm (e b),?_⟩
  rw [A.literal_band_pair_straight_quotient_chart_jet_restrict j q b]
  exact book_native_mfderiv_two_sided_inverse e b

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
