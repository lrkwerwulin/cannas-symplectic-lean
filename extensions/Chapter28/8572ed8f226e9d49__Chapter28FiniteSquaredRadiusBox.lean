import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric Topology
namespace CannasHarness.Chapter28FiniteSquaredRadiusBox

variable {ι X : Type}

/-- The genuine simultaneous signed and squared coordinate domains. -/
abbrev RadiusProduct (ι X : Type) := X × (ι → ℝ)

def finiteSignedRadiusBox (U : Set X) (r : ℝ) : Set (RadiusProduct ι X) :=
  U ×ˢ Set.pi univ (fun _ : ι ↦ Ioo (-r) r)

def finiteOpenSquaredRadiusBox (U : Set X) (r : ℝ) : Set (RadiusProduct ι X) :=
  U ×ˢ Set.pi univ (fun _ : ι ↦ Ioo 0 (r^2))

def finiteHalfSquaredRadiusBox (U : Set X) (r : ℝ) : Set (RadiusProduct ι X) :=
  U ×ˢ Set.pi univ (fun _ : ι ↦ Ico 0 (r^2))

def finiteSignedSqrt (z : RadiusProduct ι X) : RadiusProduct ι X :=
  (z.1,fun i ↦ Real.sqrt (z.2 i))

theorem finiteSignedSqrt_mapsTo (U : Set X) (r : ℝ) (hr : 0 < r) :
    MapsTo finiteSignedSqrt (finiteHalfSquaredRadiusBox U r)
      (finiteSignedRadiusBox (ι:=ι) U r) := by
  intro z hz
  exact ⟨hz.1,fun i hi ↦
    ⟨(neg_lt_zero.mpr hr).trans_le (Real.sqrt_nonneg _),(Real.sqrt_lt' hr).mpr (hz.2 i hi).2⟩⟩

theorem finiteOpenSquaredRadiusBox_subset_half (U : Set X) (r : ℝ) :
    finiteOpenSquaredRadiusBox (ι:=ι) U r ⊆ finiteHalfSquaredRadiusBox U r :=
  fun _ hz ↦ ⟨hz.1,fun i hi ↦ Ioo_subset_Ico_self (hz.2 i hi)⟩

variable [TopologicalSpace X]

theorem finiteSignedSqrt_continuous : Continuous (finiteSignedSqrt (ι:=ι) (X:=X)) :=
  continuous_fst.prodMk (continuous_pi fun i↦Real.continuous_sqrt.comp
    ((continuous_apply i).comp continuous_snd))

variable [Finite ι]

theorem finiteSignedRadiusBox_isOpen (U : Set X) (hU : IsOpen U) (r : ℝ) :
    IsOpen (finiteSignedRadiusBox (ι:=ι) U r) :=
  hU.prod (isOpen_set_pi finite_univ fun _ _↦isOpen_Ioo)

theorem finiteOpenSquaredRadiusBox_isOpen (U : Set X) (hU : IsOpen U) (r : ℝ) :
    IsOpen (finiteOpenSquaredRadiusBox (ι:=ι) U r) :=
  hU.prod (isOpen_set_pi finite_univ fun _ _↦isOpen_Ioo)

section Derivative
variable [Fintype ι] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (U : Set Y) (hU : IsOpen U) (r : ℝ) (hr : 0 < r)
local notation "D" => finiteHalfSquaredRadiusBox (ι:=ι) U r
local notation "O" => finiteOpenSquaredRadiusBox (ι:=ι) U r

omit [Fintype ι] in
include hU hr in
theorem finiteHalfSquaredRadiusBox_uniqueDiffOn : UniqueDiffOn ℝ D := by
  let P : Set (ι→ℝ) := Set.pi univ (fun _↦Ico 0 (r^2))
  let Q : Set (ι→ℝ) := Set.pi univ (fun _↦Ioo 0 (r^2))
  have hP : Convex ℝ P := convex_pi fun _ _↦convex_Ico _ _
  have hQ : IsOpen Q := isOpen_set_pi finite_univ fun _ _↦isOpen_Ioo
  have hin : Q ⊆ interior P :=
    interior_maximal (fun _ hz i hi↦Ioo_subset_Ico_self (hz i hi)) hQ
  have htr : 0 < r^2 / 2 ∧ r^2 / 2 < r^2 := by constructor <;> nlinarith [sq_pos_of_pos hr]
  have hPn : (interior P).Nonempty := ⟨fun _↦r^2/2,hin (fun _ _↦htr)⟩
  exact hU.uniqueDiffOn.prod (uniqueDiffOn_convex hP hPn)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

include hU in
/-- Actual boundary-derivative extension on a simultaneous finite
sector. The convex local open box and a usable closure neighborhood
are constructed around each point; this is not an extension of the
function to negative coordinates. Empty coordinate sets are allowed. -/
theorem finiteSquaredBox_hasFDerivWithinAt
    (g : RadiusProduct ι Y → V) (A : RadiusProduct ι Y → (RadiusProduct ι Y →L[ℝ] V))
    (hg : ContinuousOn g D) (hA : ContinuousOn A D)
    (hd : ∀z∈O,HasFDerivAt g (A z) z) (z : RadiusProduct ι Y) (hz : z∈D) :
    HasFDerivWithinAt g (A z) D z := by
  obtain ⟨a,ha,hUa⟩ := Metric.isOpen_iff.mp hU z.1 hz.1
  let b : ι→ℝ := fun i ↦ (z.2 i+r^2)/2
  have hb (i : ι) : z.2 i<b i ∧ b i<r^2 := by
    have hi := (hz.2 i (mem_univ i)).2
    dsimp only [b]
    exact ⟨by linarith,by linarith⟩
  have hb0 (i : ι) : 0<b i := (hz.2 i (mem_univ i)).1.trans_lt (hb i).1
  have ha0 : 0<a/2 := by linarith
  let B := Metric.ball z.1 (a/2)
  let S : Set (RadiusProduct ι Y) := B×ˢSet.pi univ (fun i↦Ioo 0 (b i))
  have hc : closure S=closure B×ˢSet.pi univ (fun i↦Icc 0 (b i)) := by
    have hi (i : ι) : closure (Ioo (0:ℝ) (b i))=Icc 0 (b i) := closure_Ioo (hb0 i).ne
    rw [show S=B×ˢSet.pi univ (fun i↦Ioo 0 (b i)) from rfl,closure_prod_eq,closure_pi_set]
    simp only [hi]
  have hB : closure B⊆U := (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
    ((closedBall_subset_ball (by linarith)).trans hUa)
  have hC : closure S⊆D := by
    rw [hc]
    intro w hw
    exact ⟨hB hw.1,fun i hi↦⟨(hw.2 i hi).1,(hw.2 i hi).2.trans_lt (hb i).2⟩⟩
  have hSO : S⊆O := fun w hw↦
    ⟨hB (subset_closure hw.1),fun i hi↦⟨(hw.2 i hi).1,(hw.2 i hi).2.trans (hb i).2⟩⟩
  have hDS : DifferentiableOn ℝ g S := fun w hw↦
    (hd w (hSO hw)).differentiableAt.differentiableWithinAt
  have hSC : Convex ℝ S := (convex_ball _ _).prod (convex_pi fun _ _↦convex_Ioo _ _)
  have hS : IsOpen S := isOpen_ball.prod (isOpen_set_pi finite_univ fun _ _↦isOpen_Ioo)
  have hG : ∀w∈closure S,ContinuousWithinAt g S w := fun w hw↦
    (hg w (hC hw)).mono (subset_closure.trans hC)
  have hsame : (fun w : RadiusProduct ι Y↦fderiv ℝ g w)=ᶠ[𝓝[S] z] A := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hd w (hSO hw)).fderiv
  have hlimit : Tendsto (fun w : RadiusProduct ι Y↦fderiv ℝ g w) (𝓝[S] z) (𝓝 (A z)) :=
    ((hA z hz).mono (subset_closure.trans hC)).congr' hsame.symm
  have hW := hasFDerivWithinAt_closure_of_tendsto_fderiv hDS hSC hS hG hlimit
  apply hW.mono_of_mem_nhdsWithin
  let J := B×ˢSet.pi univ (fun i↦Iio (b i))
  have hJ : J∈𝓝 z := (isOpen_ball.prod (isOpen_set_pi finite_univ fun _ _↦isOpen_Iio)).mem_nhds
    ⟨mem_ball_self ha0,fun i _↦(hb i).1⟩
  refine mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds hJ) self_mem_nhdsWithin) ?_
  rw [hc]
  intro w hw
  exact ⟨subset_closure hw.1.1,fun i hi↦⟨(hw.2.2 i hi).1,(hw.1.2 i hi).le⟩⟩
end Derivative
end CannasHarness.Chapter28FiniteSquaredRadiusBox
