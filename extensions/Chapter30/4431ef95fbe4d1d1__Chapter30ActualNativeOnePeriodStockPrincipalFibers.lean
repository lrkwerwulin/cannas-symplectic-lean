import CannasHarness.Chapter30ActualNativeStockOrbitPeriodIntegral
import CannasHarness.Chapter30ActualMarkedTorusUnitHaar

/-! The actual principal fiber is traversed without repetition
on one physical left-closed/right-open turn, from every
actual orbit start. No choice of a measure is involved. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle Ch30ActualPhaseHaar Ch27ClosedLiftLattice

theorem book_native_circle_period_map_bijOn_Ico (a : ℝ) :
    BijOn actualBookCircleExp (Ico a (a+1)) (univ : Set Circle) := by
  refine ⟨fun _ _=>mem_univ _,?_,?_⟩
  · intro x hx y hy hxy
    let ε : ℝ := min (a+1-x) (a+1-y)/2
    have hε : 0<ε := div_pos (lt_min (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)) (by norm_num)
    have h₁ : 2*ε≤a+1-x := by
      dsimp [ε]
      linarith [min_le_left (a+1-x) (a+1-y)]
    have h₂ : 2*ε≤a+1-y := by
      dsimp [ε]
      linarith [min_le_right (a+1-x) (a+1-y)]
    have hx' : x∈Ioc (a-ε) ((a-ε)+1) := ⟨by linarith [hx.1],by linarith⟩
    have hy' : y∈Ioc (a-ε) ((a-ε)+1) := ⟨by linarith [hy.1],by linarith⟩
    exact actual_period_one_circle_inj_on_half_open_unit (a-ε) hx' hy' hxy
  · intro g _
    obtain ⟨r,hr⟩ := actual_book_circle_exp_surjective g
    let k : ℤ := ⌊r-a⌋
    let x : ℝ := a+Int.fract (r-a)
    have hx : x∈Ico a (a+1) := by
      change a≤a+Int.fract (r-a) ∧ a+Int.fract (r-a)<a+1
      exact ⟨by linarith [Int.fract_nonneg (r-a)],by linarith [Int.fract_lt_one (r-a)]⟩
    have hxk : x+(k:ℝ)=r := by
      dsimp [x,k]
      linarith [Int.fract_add_floor (r-a)]
    have hOne : actualBookCircleExp (k:ℝ)=1 :=
      (actual_book_circle_exp_eq_one_iff (k:ℝ)).mpr ⟨k,rfl⟩
    have hh := actual_book_circle_exp_add x (k:ℝ)
    rw [hxk,hr,hOne,mul_one] at hh
    exact ⟨x,hx,hh.symm⟩

variable {F E P B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace F P]
  [TopologicalSpace B] [ChartedSpace E B] {π : P→B} {act : SmoothAction StockCircleModel Circle F P}
variable (hπ : ∀ g p,π (act.action g p)=π p)
local notation "Orbit" => bookNativeStockPeriodOrbit act

include hπ in
omit [TopologicalSpace B] in
theorem book_native_stock_orbit_preserves_base (z : P) (t : ℝ) :
    π (Orbit z t)=π z := hπ (actualBookCircleExp t) z

variable (A : BookNativeStockCircleAtlas (E:=E) π act)
include A hπ

theorem BookNativeStockCircleAtlas.action_bijOn_fiber (z : P) :
    BijOn (fun g : Circle=>act.action g z) univ (π⁻¹' {π z}) := by
  refine ⟨fun g _=>hπ g z,fun g _ k _ e=>A.free z g k e,?_⟩
  intro y hy
  have hyz : π y=π z := hy
  obtain ⟨i,hi⟩ := A.cover.covers (π z)
  have hiy : π y∈A.cover.opens i := hyz.symm ▸ hi
  let g := A.coord i y*(A.coord i z)⁻¹
  refine ⟨g,mem_univ _,?_⟩
  calc
    act.action g z = act.action g (act.action (A.coord i z) (A.sec i (π z))) :=
      congrArg (act.action g) (A.coordRecovers i z hi).symm
    _ = act.action (g*A.coord i z) (A.sec i (π z)) := (act.mul _ _ _).symm
    _ = y := by
      have he : g*A.coord i z=A.coord i y := by simp [g,mul_assoc]
      rw [he,←hyz,A.coordRecovers i y hiy]

theorem BookNativeStockCircleAtlas.period_orbit_bijOn_fiber (z : P) (a : ℝ) :
    BijOn (Orbit z) (Ico a (a+1)) (π⁻¹' {π z}) :=
  (A.action_bijOn_fiber hπ z).comp (book_native_circle_period_map_bijOn_Ico a)

#print axioms book_native_circle_period_map_bijOn_Ico
#print axioms book_native_stock_orbit_preserves_base
#print axioms BookNativeStockCircleAtlas.action_bijOn_fiber
#print axioms BookNativeStockCircleAtlas.period_orbit_bijOn_fiber
end CannasHarness.Smooth.Ch30NativeChern
