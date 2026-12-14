import CannasHarness.Chapter30ActualNativeRawMomentBand

/-! The genuine product of an existing native marked principal atlas
with the actual open real clock. Unlike an arbitrary replacement
quotient, its sections, phase coordinates, and full actions are
literal products of those on the same reference level and quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2950000
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualBasicBand
open Ch30NativeChern Ch30BookCircle

variable {F Qm P Q : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Qm] [NormedSpace ℝ Qm]
  [TopologicalSpace P] [ChartedSpace F P] [TopologicalSpace Q] [ChartedSpace Qm Q]
local notation "IP" => 𝓘(ℝ,F)
local notation "IQ" => 𝓘(ℝ,Qm)
local notation "IC" => 𝓘(ℝ,StockCircleModel)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IJ" => 𝓘(ℝ,F×ℝ)
local notation "IK" => 𝓘(ℝ,Qm×ℝ)
local notation:max "Clock(" r ")" => BookNativeMomentClock r

def actualNativeStockClockAction
    (act : SmoothAction StockCircleModel Circle F P) (r : ℝ) :
    SmoothAction StockCircleModel Circle (F×ℝ) (P×Clock(r)) where
  action g p := (act.action g p.1,p.2)
  one p := Prod.ext (act.one p.1) rfl
  mul g h p := Prod.ext (act.mul g h p.1) rfl
  smooth := by
    simp only [modelWithCornersSelf_prod]
    have h : ContMDiff (ModelWithCorners.prod IC (ModelWithCorners.prod IP IR)) IP ∞
        (fun q : Circle×(P×Clock(r))=>act.action q.1 q.2.1) :=
      act.smooth.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))
    exact h.prodMk (contMDiff_snd.comp contMDiff_snd)

def actualNativeStockClockProjection (π : P→Q) (r : ℝ) : P×Clock(r)→Q×Clock(r) :=
  fun p=>(π p.1,p.2)

theorem actual_native_stock_clock_projection_smooth {π : P→Q} (hπ : ContMDiff IP IQ ∞ π) (r : ℝ) :
    ContMDiff IJ IK ∞ (actualNativeStockClockProjection π r) := by
  simp only [modelWithCornersSelf_prod]
  exact (hπ.comp contMDiff_fst).prodMk contMDiff_snd

theorem actual_native_stock_clock_first_smooth (r : ℝ) :
    ContMDiff IJ IP ∞ (Prod.fst : P×Clock(r)→P) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst

theorem actual_native_stock_clock_time_smooth (r : ℝ) :
    ContMDiff IJ IR ∞ (fun p : P×Clock(r)=>p.2.val) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_subtype_val.comp contMDiff_snd

/-- This is an actual product principal atlas, with the original
local phase and unit sections untouched on the first component. -/
def actualNativeStockClockAtlas {π : P→Q} {act : SmoothAction StockCircleModel Circle F P}
    (A : BookNativeStockCircleAtlas (E:=Qm) π act) (r : ℝ) :
    BookNativeStockCircleAtlas (E:=Qm×ℝ) (actualNativeStockClockProjection π r)
      (actualNativeStockClockAction act r) where
  projectionSmooth := actual_native_stock_clock_projection_smooth A.projectionSmooth r
  free p g h he := A.free p.1 g h (congrArg Prod.fst he)
  cover :=
    { Index := A.cover.Index
      opens := fun i=>A.cover.opens i ×ˢ univ
      open_opens := fun i=>(A.cover.open_opens i).prod isOpen_univ
      covers p := by
        obtain ⟨i,hi⟩ := A.cover.covers p.1
        exact ⟨i,hi,mem_univ _⟩ }
  sec i p := (A.sec i p.1,p.2)
  secProject i p hp := Prod.ext (A.secProject i p.1 hp.1) rfl
  secSmooth i := by
    rw [modelWithCornersSelf_prod,modelWithCornersSelf_prod]
    exact ((A.secSmooth i).comp contMDiffOn_fst (fun _ hx=>hx.1)).prodMk contMDiffOn_snd
  coord i p := A.coord i p.1
  coordSmooth i := by
    rw [modelWithCornersSelf_prod]
    exact (A.coordSmooth i).comp contMDiffOn_fst (fun _ hx=>hx.1)
  coordRecovers i p hp := Prod.ext (A.coordRecovers i p.1 hp.1) rfl

/-- The native velocity at true positive period-one time zero. -/
def actualNativeStockBandOrbitJet (act : SmoothAction StockCircleModel Circle F P) (p : P) : F :=
  (show ℝ→L[ℝ]F from mfderiv IR IP (fun t : ℝ=>act.action (actualBookCircleExp t) p) 0) 1

theorem actual_native_stock_band_action_element_smooth
    (act : SmoothAction StockCircleModel Circle F P) (g : Circle) :
    ContMDiff IP IP ∞ (act.action g) :=
  act.smooth.comp (contMDiff_const.prodMk contMDiff_id)

theorem actual_native_stock_band_period_orbit_smooth
    (act : SmoothAction StockCircleModel Circle F P) (p : P) :
    ContMDiff IR IP ∞ (fun t : ℝ=>act.action (actualBookCircleExp t) p) :=
  act.smooth.comp (actual_book_circle_exp_smooth.prodMk contMDiff_const)

theorem actual_native_stock_band_orbit_starts
    (act : SmoothAction StockCircleModel Circle F P) (p : P) :
    act.action (actualBookCircleExp 0) p=p := by rw [actual_book_circle_exp_zero,act.one]

theorem actual_native_stock_clock_orbit_jet
    (act : SmoothAction StockCircleModel Circle F P) (r : ℝ) (x : P×Clock(r)) :
    actualNativeStockBandOrbitJet (actualNativeStockClockAction act r) x=
      (actualNativeStockBandOrbitJet act x.1,0) := by
  let a (t : ℝ) := act.action (actualBookCircleExp t) x.1
  unfold actualNativeStockBandOrbitJet
  change (show ℝ→L[ℝ](F×ℝ) from mfderiv IR IJ (fun t : ℝ=>(a t,x.2)) 0) (1:ℝ)=_
  rw [modelWithCornersSelf_prod]
  have h := (actual_native_stock_band_period_orbit_smooth act x.1).mdifferentiableAt (by simp) (x:=0)
  rw [mfderiv_prodMk h (mdifferentiableAt_const (c:=x.2)),mfderiv_const]
  rfl

theorem actual_native_stock_clock_orbit_first_jet
    (act : SmoothAction StockCircleModel Circle F P) (r : ℝ) (x : P×Clock(r)) :
    (show (F×ℝ)→L[ℝ]F from mfderiv IJ IP (Prod.fst:P×Clock(r)→P) x)
      (actualNativeStockBandOrbitJet (actualNativeStockClockAction act r) x)=
      actualNativeStockBandOrbitJet act x.1 := by
  rw [actual_native_stock_clock_orbit_jet,modelWithCornersSelf_prod,mfderiv_fst]
  rfl

/-- An actual invariant smooth map kills the actual native period-one
orbit velocity, by differentiating the original constant orbit image. -/
theorem actual_native_stock_band_invariant_jet_zero
    (act : SmoothAction StockCircleModel Circle F P) (f : P→Q) (hf : ContMDiff IP IQ ∞ f)
    (hInv : ∀ g p,f (act.action g p)=f p) (p : P) :
    (show F→L[ℝ]Qm from mfderiv IP IQ f p) (actualNativeStockBandOrbitJet act p)=0 := by
  let u (t : ℝ) := act.action (actualBookCircleExp t) p
  have hu := (actual_native_stock_band_period_orbit_smooth act p).mdifferentiableAt (by simp) (x:=0)
  have h0 : u 0=p := actual_native_stock_band_orbit_starts act p
  have he : f∘u=(fun _ : ℝ=>f p) := funext fun t=>hInv (actualBookCircleExp t) p
  let J (x : P) : F→L[ℝ]Qm := mfderiv IP IQ f x
  have h := mfderiv_comp (0:ℝ) (hf.mdifferentiableAt (by simp)) hu
  change (show ℝ→L[ℝ]Qm from mfderiv IR IQ (f∘u) 0)=
    (J (u 0)).comp (show ℝ→L[ℝ]F from mfderiv IR IP u 0) at h
  rw [he,mfderiv_const,congrArg J h0] at h
  exact (DFunLike.congr_fun h (1:ℝ)).symm

#print axioms actualNativeStockClockAction
#print axioms actualNativeStockClockAtlas
#print axioms actual_native_stock_clock_orbit_jet
#print axioms actual_native_stock_clock_orbit_first_jet
#print axioms actual_native_stock_band_invariant_jet_zero
end CannasHarness.Smooth.Ch30ActualBasicBand
