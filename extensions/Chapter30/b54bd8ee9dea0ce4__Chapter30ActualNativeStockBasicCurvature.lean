import CannasHarness.Chapter30ActualStockCircleTotalCompact
import CannasHarness.Chapter30ActualNativeCurvatureSectionGlue

/-! Actual basic identity, from the native local phase gauge
of the identity section and the proved local d²=0. No given
base curvature or basicness assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle
universe u
variable {E F P : Type*} {B : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "IB" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,StockCircleModel)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem book_native_section_comp_exterior
    (π : P→B) (hπ : ContMDiff IP IB ∞ π)
    (V : Set B) (hV : IsOpen V) (s : B→P) (hs : ContMDiffOn IB IP ∞ s V)
    (α : Form F P 1) (hα : α.IsSmooth) (p : P) (hp : π p∈V) :
    Form.exteriorDerivative (Form.pullback (E:=F) (s∘π) α) p=
      Form.pullback π (Form.exteriorDerivative (Form.pullback (E:=E) s α)) p := by
  let W := π ⁻¹' V
  have hW : IsOpen W := hV.preimage hπ.continuous
  have hS : ContMDiffOn IP IP ∞ (s∘π) W := hs.comp hπ.contMDiffOn (fun _ h => h)
  rw [Ch16LocalExteriorCalculus.exteriorDerivative_pullback_onOpen (s∘π) hW hS α hα p hp]
  have hD := mfderiv_comp p ((hs.contMDiffAt (hV.mem_nhds hp)).mdifferentiableAt (by simp))
    (hπ.mdifferentiableAt (by simp))
  change (Form.exteriorDerivative α (s (π p))).compContinuousLinearMap (mfderiv IP IP (s∘π) p)=
    (Form.exteriorDerivative (Form.pullback (E:=E) s α) (π p)).compContinuousLinearMap (mfderiv IP IB π p)
  rw [Ch16LocalExteriorCalculus.exteriorDerivative_pullback_onOpen s hV hs α hα (π p) hp,hD]
  ext v
  rfl

variable {act : SmoothAction StockCircleModel Circle F P} {π : P→B}

private theorem book_native_stock_identity_section_curvature_at
    [FiniteDimensional ℝ F] [T2Space P] [CompactSpace P]
    {A : BookNativeStockCircleAtlas (E:=E) π act} (L : BookNativeStockLiftedAtlas A)
    (α : Form F P 1) (hα : α.IsSmooth)
    (hInv : ∀ g p (v : F),Form.eval₁ α (act.action g p)
      ((show F→L[ℝ]F from mfderiv IP IP (act.action g) p) v)=Form.eval₁ α p v)
    (hNorm : ∀ p : P,Form.eval₁ α p
      ((show ℝ→L[ℝ]F from mfderiv IR IP (fun t : ℝ => act.action (actualBookCircleExp t) p) 0) 1)=1)
    (i : L.cover.Index) (p : P) (hp : π p∈L.cover.opens i) :
    Form.exteriorDerivative α p=
      Form.pullback π (Form.exteriorDerivative (Form.pullback (E:=E) (L.sections i) α)) p := by
  let W := π ⁻¹' L.cover.opens i
  have hW : IsOpen W := (L.cover.open_opens i).preimage A.projectionSmooth.continuous
  let q := A.coord (L.label i)
  have hq : ContMDiffOn IP IC ∞ q W :=
    (A.coordSmooth (L.label i)).mono (fun _ h => L.subordinate i h)
  obtain ⟨T,hT,hpT,hTW,f,hfc,hLift⟩ := book_native_phase_exists_local_log W hW q hq.continuousOn p hp
  have hf := book_continuous_period_one_lift_smoothOn q f T hT (hq.mono hTW) hfc hLift
  let s := L.sections i ∘ π
  have hs : ContMDiffOn IP IP ∞ s W :=
    (L.sections_smooth i).comp A.projectionSmooth.contMDiffOn (fun _ h => h)
  have he : EqOn (bookNativeFormView (α-Form.pullback (E:=F) s α))
      (bookNativeFormView (bookNativeCechDifferential f)) T := by
    intro y hy
    have hfA : ContMDiffAt IP IR ∞ f y := hf.contMDiffAt (hT.mem_nhds hy)
    have hAct : (id : P→P) =ᶠ[𝓝 y] fun z => act.action (actualBookCircleExp (f z)) (s z) := by
      filter_upwards [hT.mem_nhds hy] with z hz
      change z=act.action (actualBookCircleExp (f z)) (A.sec (L.label i) (π z))
      rw [hLift z hz]
      exact (A.coordRecovers (L.label i) z (L.subordinate i (hTW hz))).symm
    apply book_native_cech_oneForm_ext_of_eval (α-Form.pullback (E:=F) s α) (bookNativeCechDifferential f) y
    intro v
    have hg := book_native_gauge_oneForm_eval act actualBookCircleExp actual_book_circle_exp_smooth
      actual_book_circle_exp_zero actual_book_circle_exp_add α hInv hNorm s id f y
      (hfA.mdifferentiableAt (by simp))
      ((hs.contMDiffAt (hW.mem_nhds (hTW hy))).mdifferentiableAt (by simp)) hAct v
    rw [book_native_eval_one_pullback (E:=F) id α y v,
      show (mfderiv IP IP (id:P→P) y:F→L[ℝ]F)=ContinuousLinearMap.id ℝ F from mfderiv_id,
      ContinuousLinearMap.id_apply] at hg
    rw [book_native_cech_differential_eval _ _ hfA]
    exact hg
  have hh := book_native_cech_patch_exterior_congr_at _ _ T hT he p hpT
  have hαT : α.IsSmoothOn T :=
    book_native_cech_form_smoothOn_mono _ ((book_native_cech_smoothOn_univ _).mpr hα) (subset_univ T)
  rw [book_native_cech_patch_exterior_sub _ _ T hT hαT
      (book_native_pullback_smooth_on_open α hα s T hT (hs.mono hTW)) p hpT,
    book_native_cech_exterior_differential_zero T hT f hf p hpT] at hh
  exact (sub_eq_zero.mp hh).trans
    (book_native_section_comp_exterior π A.projectionSmooth _ (L.cover.open_opens i)
      (L.sections i) (L.sections_smooth i) α hα p hp)

variable [FiniteDimensional ℝ E] [T2Space B] [CompactSpace B]
  [FiniteDimensional ℝ F] [T2Space P]

/-- Genuine basic curvature and its exact canonical first
Chern comparison from the original smooth compact-base
stock atlas and normalized invariant connection. Compactness
of the total space and the lifted cover are derived. -/
theorem book_native_stock_connection_constructs_basic_curvature
    (A : BookNativeStockCircleAtlas (E:=E) π act) (α : Form F P 1) (hα : α.IsSmooth)
    (hInv : ∀ g p (v : F),Form.eval₁ α (act.action g p)
      ((show F→L[ℝ]F from mfderiv IP IP (act.action g) p) v)=Form.eval₁ α p v)
    (hNorm : ∀ p : P,Form.eval₁ α p
      ((show ℝ→L[ℝ]F from mfderiv IR IP (fun t : ℝ => act.action (actualBookCircleExp t) p) 0) 1)=1) :
    ∃ (β : Form E B 2) (hβs : β.IsSmooth) (hβc : β.IsClosed),
      Form.exteriorDerivative α=Form.pullback π β ∧
      bookNativeIntegralCechComparison (E:=E) A.chern=bookNativeNegativeCurvatureClass β hβs hβc := by
  letI : CompactSpace P := isCompact_univ_iff.mp (book_native_stock_circle_total_isCompact A)
  let L := Classical.choice A.exists_lifted
  obtain ⟨β,hβs,hβc,hβP⟩ := book_native_actual_connection_section_curvature L α hα hInv hNorm
  have hb : Form.exteriorDerivative α=Form.pullback π β := by
    funext p
    obtain ⟨i,hi⟩ := L.cover.covers (π p)
    rw [book_native_stock_identity_section_curvature_at L α hα hInv hNorm i p hi]
    exact congrArg (fun q : E [⋀^Fin 2]→L[ℝ]ℝ =>
      q.compContinuousLinearMap (show F→L[ℝ]E from mfderiv IP IB π p)) (hβP i (π p) hi)
  obtain ⟨_,_,hc⟩ := book_native_stock_canonical_chern_eq_negative_curvature A α hα hInv hNorm β hb
  exact ⟨β,hβs,hβc,hb,hc⟩

omit [FiniteDimensional ℝ E] [T2Space B] [CompactSpace B]
  [FiniteDimensional ℝ F] [T2Space P] in
/-- The actual section derivative also proves uniqueness of
the descended curvature, without any topological compactness. -/
theorem book_native_stock_basic_curvature_unique
    (A : BookNativeStockCircleAtlas (E:=E) π act) (α : Form F P 1) (hα : α.IsSmooth)
    (β Γ : Form E B 2) (hβ : Form.exteriorDerivative α=Form.pullback π β)
    (hΓ : Form.exteriorDerivative α=Form.pullback π Γ) : β=Γ := by
  funext x
  obtain ⟨i,hi⟩ := A.cover.covers x
  exact (book_native_section_curvature_at π A.projectionSmooth _ (A.cover.open_opens i) _
    (A.secSmooth i) (A.secProject i) α hα β hβ x hi).symm.trans
    (book_native_section_curvature_at π A.projectionSmooth _ (A.cover.open_opens i) _
      (A.secSmooth i) (A.secProject i) α hα Γ hΓ x hi)

#print axioms book_native_section_comp_exterior
#print axioms book_native_stock_connection_constructs_basic_curvature
#print axioms book_native_stock_basic_curvature_unique
end CannasHarness.Smooth.Ch30NativeChern
