import CannasHarness.Chapter30ActualNativeRawMomentBand

/-! Actual transport from the original real-model principal
charts and action to the stock period-one atlas. The period
coefficient is measured by the literal jet of the smooth
multiplicative marking, not supplied as a scalar witness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle
universe u
variable {G F H Z : Type*} {B : Type u} [TopologicalSpace G] [Group G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace B] [ChartedSpace H B]
local notation "IF" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,StockCircleModel)
local notation "Mark" => Diffeomorph IC IR Circle G ∞

theorem book_native_mark_one (j : Mark) (hMul : ∀ a b,j (a*b)=j a*j b) :
    j 1=1 := by
  apply mul_left_cancel (a:=j (1:Circle))
  simpa only [one_mul,mul_one] using (hMul 1 1).symm

def bookNativeMarkGain (j : Mark) : ℝ :=
  mfderiv IC IR j (1:Circle) actualBookCircleGenerator

omit [Group G] in
theorem book_native_mark_gain_ne_zero [IsManifold 𝓘(ℝ,ℝ) ∞ G] (j : Mark) :
    bookNativeMarkGain j≠0 := by
  let L : StockCircleModel→L[ℝ]ℝ := mfderiv IC IR j (1:Circle)
  have hL : Injective L := (j.mfderivToContinuousLinearEquiv (by simp) (1:Circle)).injective
  intro h
  apply actual_book_circle_generator_ne_zero
  apply hL
  rw [map_zero]
  exact h

def bookNativeRealCircleOrbitJet (φ : SmoothAction ℝ G F Z) (z : Z) : F :=
  (show ℝ→L[ℝ] F from mfderiv IR IF (fun g : G => φ.action g z) (1:G)) 1

omit [Group G] in
theorem book_native_mark_gain_exp_jet (j : Mark) :
    (show ℝ→L[ℝ]ℝ from mfderiv IR IR (j ∘ actualBookCircleExp) 0) 1=bookNativeMarkGain j := by
  have hh := mfderiv_comp (0:ℝ) (j.contMDiff.mdifferentiableAt (by simp))
    (actual_book_circle_exp_smooth.mdifferentiableAt (by simp))
  have he := DFunLike.congr_fun hh (1:ℝ)
  let J : ℝ→L[ℝ]StockCircleModel := mfderiv IR IC actualBookCircleExp 0
  change _=(show StockCircleModel→L[ℝ]ℝ from mfderiv IC IR j (actualBookCircleExp 0)) (J 1) at he
  rw [actual_book_circle_exp_zero] at he
  exact he

theorem book_native_marked_real_orbit_jet (j : Mark) (hMul : ∀ a b,j (a*b)=j a*j b)
    (φ : SmoothAction ℝ G F Z) (z : Z) :
    (show ℝ→L[ℝ]F from mfderiv IR IF (fun r : ℝ => φ.action (j (actualBookCircleExp r)) z) 0) 1=
      bookNativeMarkGain j • bookNativeRealCircleOrbitJet (F:=F) φ z := by
  let f : G→Z := fun g => φ.action g z
  let e : ℝ→G := j ∘ actualBookCircleExp
  let J : ℝ→L[ℝ]ℝ := mfderiv IR IR e 0
  have hE : ContMDiff IR IR ∞ e := j.contMDiff.comp actual_book_circle_exp_smooth
  have hE₀ : e 0=1 := by
    change j (actualBookCircleExp 0)=1
    rw [actual_book_circle_exp_zero,book_native_mark_one j hMul]
  have hF : ContMDiff IR IF ∞ f := φ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hD := mfderiv_comp (0:ℝ) (hF.mdifferentiableAt (by simp)) (hE.mdifferentiableAt (by simp))
  have hv := DFunLike.congr_fun hD (1:ℝ)
  change _=(show ℝ→L[ℝ]F from mfderiv IR IF f (e 0)) (J 1) at hv
  rw [hE₀,show J 1=bookNativeMarkGain j from book_native_mark_gain_exp_jet j] at hv
  change _=(bookNativeMarkGain j) •
    (show ℝ→L[ℝ] F from mfderiv IR IF f (1:G)) 1
  calc
    _ = (show ℝ→L[ℝ]F from mfderiv IR IF f (1:G)) (bookNativeMarkGain j) := hv
    _ = _ := by rw [←map_smul,smul_eq_mul,mul_one]

def bookNativeMarkedStockAction (j : Mark) (hMul : ∀ a b,j (a*b)=j a*j b)
    (φ : SmoothAction ℝ G F Z) : SmoothAction StockCircleModel Circle F Z where
  action := fun g z => φ.action (j g) z
  one z := by rw [book_native_mark_one j hMul,φ.one]
  mul g h z := by rw [hMul,φ.mul]
  smooth := φ.smooth.comp ((j.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

structure BookNativeRawRealPrincipalCharts (π : Z→B) (φ : SmoothAction ℝ G F Z) where
  projectionSmooth : ContMDiff IF IB ∞ π
  projectionInvariant : ∀ g z,π (φ.action g z)=π z
  free : ∀ z g h,φ.action g z=φ.action h z → g=h
  cover : BookNativeCechOpenCover B
  sec : cover.Index→B→Z
  secProject : ∀ i x,x∈cover.opens i → π (sec i x)=x
  secSmooth : ∀ i,ContMDiffOn IB IF ∞ (sec i) (cover.opens i)
  coord : cover.Index→Z→G
  coordSmooth : ∀ i,ContMDiffOn IF IR ∞ (coord i) (π ⁻¹' cover.opens i)
  coordRecovers : ∀ i z,π z∈cover.opens i → φ.action (coord i z) (sec i (π z))=z

variable {π : Z→B} {φ : SmoothAction ℝ G F Z}
local notation "Raw" => BookNativeRawRealPrincipalCharts (H:=H) π φ

def BookNativeRawRealPrincipalCharts.markedAtlas (A : Raw)
    (j : Mark) (hMul : ∀ a b,j (a*b)=j a*j b) :
    BookNativeStockCircleAtlas (E:=H) π (bookNativeMarkedStockAction j hMul φ) where
  projectionSmooth := A.projectionSmooth
  free p a b hab := j.injective (A.free p (j a) (j b) hab)
  cover := A.cover
  sec := A.sec
  secProject := A.secProject
  secSmooth := A.secSmooth
  coord := fun i => j.symm ∘ A.coord i
  coordSmooth i := j.symm.contMDiff.comp_contMDiffOn (A.coordSmooth i)
  coordRecovers i p hp := by
    change φ.action (j (j.symm (A.coord i p))) (A.sec i (π p))=p
    rw [j.apply_symm_apply]
    exact A.coordRecovers i p hp

theorem BookNativeRawRealPrincipalCharts.base_compact [CompactSpace Z] (A : Raw) :
    CompactSpace B := by
  have hs : Surjective π := by
    intro x
    obtain ⟨i,hi⟩ := A.cover.covers x
    exact ⟨A.sec i x,A.secProject i x hi⟩
  apply isCompact_univ_iff.mp
  have he : π '' (univ:Set Z)=univ := eq_univ_iff_forall.mpr (fun x => by
    obtain ⟨z,hz⟩ := hs x
    exact ⟨z,mem_univ z,hz⟩)
  rw [←he]
  exact isCompact_univ.image A.projectionSmooth.continuous

theorem BookNativeRawRealPrincipalCharts.real_orbit_is_vertical (A : Raw) (z : Z) :
    (show F→L[ℝ]H from mfderiv IF IB π z) (bookNativeRealCircleOrbitJet (F:=F) φ z)=0 := by
  let f : G→Z := fun g => φ.action g z
  have hf : ContMDiff IR IF ∞ f := φ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hF : f 1=z := φ.one z
  have hComp : π∘f=fun _ => π z := funext (fun g => A.projectionInvariant g z)
  have hD := mfderiv_comp (1:G) (A.projectionSmooth.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  rw [hComp,mfderiv_const,hF] at hD
  exact (DFunLike.congr_fun hD (1:ℝ)).symm

def bookNativeRawOneCovector (α : Form F Z 1) (z : Z) : F→L[ℝ]ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=F) (F:=ℝ) (0:Fin 1)).symm (α z)

theorem book_native_raw_one_covector_apply (α : Form F Z 1) (z : Z) (v : F) :
    bookNativeRawOneCovector α z v=Form.eval₁ α z v := by
  change α z (fun _ => v)=α z ![v]
  congr 1
  funext i
  fin_cases i
  rfl

theorem book_native_eval_one_form_smul (a : ℝ) (α : Form F Z 1) (z : Z) (v : F) :
    Form.eval₁ (a • α) z v=a*Form.eval₁ α z v := rfl

variable [IsManifold 𝓘(ℝ,ℝ) ∞ G]

theorem book_native_marked_atlas_connection_unit
    (j : Mark) (hMul : ∀ a b,j (a*b)=j a*j b) (φ : SmoothAction ℝ G F Z)
    (α : Form F Z 1) (hNorm : ∀ z,Form.eval₁ (E:=F) α z (bookNativeRealCircleOrbitJet (F:=F) φ z)=1) :
    ∀ z,Form.eval₁ (E:=F) ((bookNativeMarkGain j)⁻¹ • α) z
      ((show ℝ→L[ℝ]F from mfderiv IR IF
        (fun r : ℝ => (bookNativeMarkedStockAction j hMul φ).action (actualBookCircleExp r) z) 0) 1)=1 := by
  intro z
  change Form.eval₁ (E:=F) ((bookNativeMarkGain j)⁻¹ • α) z
    ((show ℝ→L[ℝ]F from mfderiv IR IF (fun r : ℝ => φ.action (j (actualBookCircleExp r)) z) 0) 1)=1
  let L := bookNativeRawOneCovector α z
  let J : ℝ→L[ℝ]F := mfderiv IR IF (fun r : ℝ => φ.action (j (actualBookCircleExp r)) z) 0
  have hL : L (bookNativeRealCircleOrbitJet (F:=F) φ z)=1 :=
    (book_native_raw_one_covector_apply α z _).trans (hNorm z)
  calc
    _ = (bookNativeMarkGain j)⁻¹ * L (J 1) := by
      rw [book_native_eval_one_form_smul,book_native_raw_one_covector_apply]
    _ = (bookNativeMarkGain j)⁻¹ * L (bookNativeMarkGain j • bookNativeRealCircleOrbitJet (F:=F) φ z) :=
      congrArg (fun v : F => (bookNativeMarkGain j)⁻¹ * L v) (book_native_marked_real_orbit_jet j hMul φ z)
    _ = 1 := by
      rw [map_smul,hL,smul_eq_mul,mul_one,inv_mul_cancel₀ (book_native_mark_gain_ne_zero j)]

#print axioms book_native_mark_gain_exp_jet
#print axioms book_native_marked_real_orbit_jet
#print axioms BookNativeRawRealPrincipalCharts.markedAtlas
#print axioms BookNativeRawRealPrincipalCharts.real_orbit_is_vertical
#print axioms book_native_marked_atlas_connection_unit
end CannasHarness.Smooth.Ch30NativeChern
