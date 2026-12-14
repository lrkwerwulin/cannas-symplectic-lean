import CannasHarness.Chapter30ActualNativePeriodOnePhaseDifferential
import CannasHarness.Chapter30ActualNativeStockCanonicalChern
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! In every genuine principal chart, the actual period-one
phase differential is invariant under the original action and
evaluates to +1 on the actual exponential orbit tangent. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

noncomputable section
open Set Filter Topology Manifold Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle

variable {F E P B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace F P]
  [TopologicalSpace B] [ChartedSpace E B]
local notation "IP" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,StockCircleModel)

variable {π : P→B} {act : SmoothAction StockCircleModel Circle F P}
local notation "Atlas" => BookNativeStockCircleAtlas (E:=E) π act
variable (A : BookNativeStockCircleAtlas (E:=E) π act) (hπ : ∀ g p,π (act.action g p)=π p)
include A
local notation "W" => (fun i : A.cover.Index=>π⁻¹' A.cover.opens i)

theorem BookNativeStockCircleAtlas.phaseDomain_open (i : A.cover.Index) : IsOpen (W i) :=
  (A.cover.open_opens i).preimage A.projectionSmooth.continuous

include hπ in
theorem BookNativeStockCircleAtlas.coord_action (i : A.cover.Index)
    (g : Circle) (p : P) (hp : p∈W i) :
    A.coord i (act.action g p)=g*A.coord i p := by
  have hp' : act.action g p∈W i := by
    change π (act.action g p)∈A.cover.opens i
    rwa [hπ]
  have hleft := A.coordRecovers i (act.action g p) hp'
  rw [hπ g p] at hleft
  apply A.free (A.sec i (π p)) _ _
  rw [hleft,act.mul,A.coordRecovers i p hp]

def BookNativeStockCircleAtlas.phaseDifferential (i : A.cover.Index) : Form F P 1 :=
  bookNativePeriodOnePhaseDifferential (W i) (A.phaseDomain_open i) (A.coord i) (A.coordSmooth i)

variable [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "Θ" => A.phaseDifferential

include hπ in
theorem BookNativeStockCircleAtlas.phaseDifferential_action (i : A.cover.Index)
    (g : Circle) (p : P) (hp : p∈W i) (v : F) :
    Form.eval₁ (Θ i) (act.action g p)
      ((show F→L[ℝ]F from mfderiv IP IP (act.action g) p) v)=Form.eval₁ (Θ i) p v := by
  let s := act.action g
  have hs : ContMDiff IP IP ∞ s := act.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hsp : s p∈W i := by
    change π (act.action g p)∈A.cover.opens i
    rwa [hπ]
  let L := bookNativeSmoothPhaseLogAt (W i) (A.phaseDomain_open i) (A.coord i) (A.coordSmooth i) (s p) hsp
  let T := W i ∩ s⁻¹' L.patch
  have hT : IsOpen T := (A.phaseDomain_open i).inter (L.isOpen_patch.preimage hs.continuous)
  have hpT : p∈T := ⟨hp,L.mem_patch⟩
  obtain ⟨a,ha⟩ := actual_book_circle_exp_surjective g
  let k : P→ℝ := L.log∘s
  let b : P→ℝ := fun _=>a
  have hk : ContMDiffOn IP IR ∞ k T := L.smooth.comp hs.contMDiffOn (fun _ hy=>hy.2)
  have hb : ContMDiffOn IP IR ∞ b T := contMDiffOn_const
  have hlog : EqOn (actualBookCircleExp ∘ (k-b)) (A.coord i) T := by
    intro y hy
    apply mul_left_cancel (a:=g)
    change g*actualBookCircleExp (L.log (s y)-a)=g*A.coord i y
    calc
      _ = actualBookCircleExp (a+(L.log (s y)-a)) := by rw [actual_book_circle_exp_add,ha]
      _ = actualBookCircleExp (L.log (s y)) := by rw [add_comm a,sub_add_cancel]
      _ = g*A.coord i y := (L.exponent hy.2).trans (A.coord_action hπ i g y hy.1)
  have hSub := book_native_cech_differential_sub_at k b T hT hk hb p hpT
  have hConst : bookNativeCechDifferential (E:=F) b p=0 :=
    book_native_cech_differential_of_local_constant b p (Filter.Eventually.of_forall (fun _=>rfl))
  rw [hConst,sub_zero] at hSub
  have hSource : Form.eval₁ (Θ i) p v=(show F→L[ℝ]ℝ from mfderiv IP IR k p) v := by
    change bookNativePeriodOnePhaseDifferential (W i) (A.phaseDomain_open i) (A.coord i)
      (A.coordSmooth i) p ![v]=_
    rw [book_native_period_one_phase_differential_eq_log _ _ _ _ T hT inter_subset_left (k-b)
      (hk.sub hb) hlog p hpT,hSub]
    exact book_native_cech_differential_eval k p (hk.contMDiffAt (hT.mem_nhds hpT)) v
  have hJ := mfderiv_comp p ((L.smooth.contMDiffAt
      (L.isOpen_patch.mem_nhds L.mem_patch)).mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  change (mfderiv IP IR k p : F→L[ℝ]ℝ)=(mfderiv IP IR L.log (s p) : F→L[ℝ]ℝ).comp
    (mfderiv IP IP s p) at hJ
  change Form.eval₁ (bookNativePeriodOnePhaseDifferential (W i) (A.phaseDomain_open i)
      (A.coord i) (A.coordSmooth i)) (s p) ((show F→L[ℝ]F from mfderiv IP IP s p) v)=
    Form.eval₁ (bookNativePeriodOnePhaseDifferential (W i) (A.phaseDomain_open i)
      (A.coord i) (A.coordSmooth i)) p v
  rw [book_native_period_one_phase_differential_eval_log _ _ _ _ L.patch L.isOpen_patch
      L.subset_domain L.log L.smooth L.exponent (s p) L.mem_patch]
  exact (DFunLike.congr_fun hJ v).symm.trans hSource.symm

include hπ in
theorem BookNativeStockCircleAtlas.phaseDifferential_period_one (i : A.cover.Index)
    (p : P) (hp : p∈W i) :
    Form.eval₁ (Θ i) p
      ((show ℝ→L[ℝ]F from mfderiv IR IP (fun t : ℝ=>act.action (actualBookCircleExp t) p) 0) 1)=1 := by
  let c : ℝ→P := fun t=>act.action (actualBookCircleExp t) p
  have hc : ContMDiff IR IP ∞ c := act.smooth.comp
    (actual_book_circle_exp_smooth.prodMk contMDiff_const)
  have hc₀ : c 0=p := by
    change act.action (actualBookCircleExp 0) p=p
    rw [actual_book_circle_exp_zero,act.one]
  let L := bookNativeSmoothPhaseLogAt (W i) (A.phaseDomain_open i) (A.coord i) (A.coordSmooth i) p hp
  let T := c⁻¹' L.patch
  have hT : IsOpen T := L.isOpen_patch.preimage hc.continuous
  have hT₀ : (0:ℝ)∈T := by
    change c 0∈L.patch
    rw [hc₀]
    exact L.mem_patch
  let f : ℝ→ℝ := L.log∘c
  let a : ℝ→ℝ := fun t=>t+L.log p
  have hf : ContMDiffOn IR IR ∞ f T := L.smooth.comp hc.contMDiffOn (fun _ hy=>hy)
  have ha : ContMDiff IR IR ∞ a := contMDiff_id.add contMDiff_const
  have hlog : EqOn (actualBookCircleExp ∘ f) (actualBookCircleExp ∘ a) T := by
    intro t ht
    calc
      actualBookCircleExp (L.log (c t)) = A.coord i (c t) := L.exponent ht
      _ = actualBookCircleExp t*A.coord i p := A.coord_action hπ i _ p hp
      _ = actualBookCircleExp (t+L.log p) := by
        rw [actual_book_circle_exp_add,show actualBookCircleExp (L.log p)=A.coord i p from L.exponent L.mem_patch]
  have he := book_native_equal_phase_log_differentials T hT f a hf ha.contMDiffOn hlog 0 hT₀
  have hval := congrArg (fun A : ℝ [⋀^Fin 1]→L[ℝ]ℝ=>A ![(1:ℝ)]) he
  change Form.eval₁ (bookNativeCechDifferential f) 0 (1:ℝ)=
    Form.eval₁ (bookNativeCechDifferential a) 0 (1:ℝ) at hval
  rw [book_native_cech_differential_eval f 0 (hf.contMDiffAt (hT.mem_nhds hT₀)),
    book_native_cech_differential_eval a 0 ha.contMDiffAt] at hval
  have hb : (mfderiv IR IR a 0 : ℝ→L[ℝ]ℝ)=ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id (0:ℝ)).add_const (L.log p)).fderiv
  rw [hb] at hval
  have hLc : c 0∈L.patch := hT₀
  have hJ := mfderiv_comp (0:ℝ) ((L.smooth.contMDiffAt
      (L.isOpen_patch.mem_nhds hLc)).mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  change (mfderiv IR IR f 0 : ℝ→L[ℝ]ℝ)=(mfderiv IP IR L.log (c 0) : F→L[ℝ]ℝ).comp
    (mfderiv IR IP c 0) at hJ
  let D : P→(F→L[ℝ]ℝ) := fun z=>by
    change TangentSpace IP z→L[ℝ]TangentSpace IR (L.log z)
    exact mfderiv IP IR L.log z
  have hD : D (c 0)=D p := congrArg D hc₀
  have hEval : (mfderiv IR IR f 0 : ℝ→L[ℝ]ℝ) (1:ℝ)=
      D p ((mfderiv IR IP c 0 : ℝ→L[ℝ]F) (1:ℝ)) :=
    (DFunLike.congr_fun hJ (1:ℝ)).trans
      (congrArg (fun T : F→L[ℝ]ℝ=>T ((mfderiv IR IP c 0 : ℝ→L[ℝ]F) (1:ℝ))) hD)
  change Form.eval₁ (bookNativePeriodOnePhaseDifferential (W i) (A.phaseDomain_open i)
    (A.coord i) (A.coordSmooth i)) p ((show ℝ→L[ℝ]F from mfderiv IR IP c 0) 1)=1
  rw [book_native_period_one_phase_differential_eval_log _ _ _ _ L.patch L.isOpen_patch
    L.subset_domain L.log L.smooth L.exponent p L.mem_patch]
  exact hEval.symm.trans hval

#print axioms BookNativeStockCircleAtlas.coord_action
#print axioms BookNativeStockCircleAtlas.phaseDifferential
#print axioms BookNativeStockCircleAtlas.phaseDifferential_action
#print axioms BookNativeStockCircleAtlas.phaseDifferential_period_one
end CannasHarness.Smooth.Ch30NativeChern
