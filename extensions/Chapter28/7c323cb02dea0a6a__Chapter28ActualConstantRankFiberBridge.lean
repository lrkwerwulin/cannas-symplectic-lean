import CannasHarness.Chapter28EuclideanSmoothImplicitPatch
import Mathlib.Analysis.Calculus.MeanValue

/-! The missing local graph/fiber bridge is PROVED, not imported from
the unrecovered historical Ch23ConstRankLocalGraph. A rank condition
forces the actual original map to be constant on the small connected
fibers of its projected-map chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Chapter28ActualConstantRankFiberBridge
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Chapter28EuclideanSmoothImplicitPatch

section Vertical
variable {V W R K : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- In a genuine projected submersion chart, equality of the actual
kernels forces all actual vertical derivatives of the original map to
vanish. Projected derivative surjectivity is DERIVED from the chart. -/
theorem projected_implicitChart_vertical_derivative_zero
    (F : V → W) (P : W →L[ℝ] R) (O : Set V) (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O)
    (hKer : ∀ y ∈ O, Function.Surjective (P.comp (fderiv ℝ F y)) →
      (P.comp (fderiv ℝ F y)).ker = (fderiv ℝ F y).ker)
    (d : OpenPartialHomeomorph V (R × K)) (hSub : d.source ⊆ O)
    (hFirst : ∀ y ∈ d.source, (d y).1 = P (F y))
    (hInv : ContDiffOn ℝ ∞ d.symm d.target)
    (z : R × K) (hz : z ∈ d.target) (k : K) :
    fderiv ℝ (F ∘ d.symm) z (0,k) = 0 := by
  let y := d.symm z
  have hy : y ∈ d.source := d.map_target hz
  have hFA : DifferentiableAt ℝ F y :=
    ((hF y (hSub hy)).contDiffAt (hO.mem_nhds (hSub hy))).differentiableAt (by simp)
  have hIA : DifferentiableAt ℝ d.symm z :=
    ((hInv z hz).contDiffAt (d.open_target.mem_nhds hz)).differentiableAt (by simp)
  let S := fderiv ℝ F y
  let B := fderiv ℝ d.symm z
  have hComp : HasFDerivAt (F ∘ d.symm) (S.comp B) z := hFA.hasFDerivAt.comp z hIA.hasFDerivAt
  have hPD : HasFDerivAt (P ∘ (F ∘ d.symm)) (P.comp (S.comp B)) z :=
    P.hasFDerivAt.comp z hComp
  have hGerm : (P ∘ (F ∘ d.symm)) =ᶠ[𝓝 z] (Prod.fst : R × K → R) := by
    filter_upwards [d.open_target.mem_nhds hz] with a ha
    change P (F (d.symm a)) = a.1
    rw [← hFirst (d.symm a) (d.map_target ha),d.right_inv ha]
  have hRead : P.comp (S.comp B) = ContinuousLinearMap.fst ℝ R K :=
    (hPD.congr_of_eventuallyEq hGerm.symm).unique hasFDerivAt_fst
  have hSur : Function.Surjective (P.comp S) := by
    intro a
    refine ⟨B (a,0),?_⟩
    exact congrArg (fun T : (R × K) →L[ℝ] R ↦ T (a,0)) hRead
  have hKill : B (0,k) ∈ (P.comp S).ker :=
    congrArg (fun T : (R × K) →L[ℝ] R ↦ T (0,k)) hRead
  rw [hKer y (hSub hy) hSur] at hKill
  rw [hComp.fderiv]
  exact hKill

end Vertical

variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A true local constant-rank graph/readout/lift for the ORIGINAL map.
The original map's fiber equality is proved via vertical derivatives
and a convex ball; it is not a supplied chart-factorization premise. -/
theorem exists_actual_constantRank_local_factorization
    (F : V → W) (O : Set V) (hO : IsOpen O) (x : V) (hx : x ∈ O)
    (hF : ContDiffOn ℝ ∞ F O)
    (hRank : ∀ y ∈ O, Module.finrank ℝ (fderiv ℝ F y).range =
      Module.finrank ℝ (fderiv ℝ F x).range) :
    let R := (fderiv ℝ F x).range
    ∃ (P : W →L[ℝ] R) (U : Set V) (A : Set R) (lift : R → V),
      IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ IsOpen A ∧ P (F x) ∈ A ∧
      lift (P (F x)) = x ∧ MapsTo lift A U ∧ ContDiffOn ℝ ∞ lift A ∧
      (∀ y ∈ U, P (F y) ∈ A ∧ F y = F (lift (P (F y)))) ∧
      (∀ a ∈ A, P (F (lift a)) = a) := by
  let T := fderiv ℝ F x
  let R := T.range
  obtain ⟨P,hRet,hSur,hKernels⟩ := exists_rangeProjection_preserves_kernel T
  let f : V → R := P ∘ F
  have hf : ContDiffOn ℝ ∞ f O := P.contDiff.comp_contDiffOn hF
  have hDF (y : V) (hy : y ∈ O) : fderiv ℝ f y = P.comp (fderiv ℝ F y) :=
    (P.hasFDerivAt.comp y (((hF y hy).contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hsf : Function.Surjective (fderiv ℝ f x) := by rw [hDF x hx]; exact hSur
  obtain ⟨d,hdx,hSub,hd0,hFirst,hD,hI⟩ := exists_actual_smooth_implicit_patch f x O hO hx hf hsf
  let K := (fderiv ℝ f x).ker
  have hVert (z : R × K) (hz : z ∈ d.target) (k : K) :
      fderiv ℝ (F ∘ d.symm) z (0,k) = 0 :=
    projected_implicitChart_vertical_derivative_zero F P O hO hF
      (fun y hy hs ↦ hKernels (fderiv ℝ F y) (hRank y hy) hs) d hSub hFirst hI z hz k
  have hCenter : (f x,(0 : K)) ∈ d.target := hd0 ▸ d.map_source hdx
  obtain ⟨A,B,hA,hB,hAx,hB0,hBox⟩ := isOpen_prod_iff.mp d.open_target (f x) (0 : K) hCenter
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hB 0 hB0
  let C : Set K := Metric.ball 0 ε
  have hC : IsOpen C := Metric.isOpen_ball
  have hC0 : (0 : K) ∈ C := Metric.mem_ball_self hε
  have hCT : A ×ˢ C ⊆ d.target := fun _ hz ↦ hBox ⟨hz.1,hBall hz.2⟩
  let U : Set V := d.source ∩ d ⁻¹' (A ×ˢ C)
  have hU : IsOpen U := d.continuousOn.isOpen_inter_preimage d.open_source (hA.prod hC)
  have hxU : x ∈ U := by
    refine ⟨hdx,?_⟩
    change d x ∈ A ×ˢ C
    rw [hd0]
    exact ⟨hAx,hC0⟩
  let lift : R → V := fun a ↦ d.symm (a,0)
  have hLift (a : R) (ha : a ∈ A) : lift a ∈ U := by
    have ht : (a,(0 : K)) ∈ d.target := hCT ⟨ha,hC0⟩
    exact ⟨d.map_target ht,by change d (d.symm (a,0)) ∈ A ×ˢ C; rw [d.right_inv ht]; exact ⟨ha,hC0⟩⟩
  have hLiftC : ContDiffOn ℝ ∞ lift A := by
    have hParam : ContDiff ℝ ∞ (fun a : R ↦ (a,(0 : K))) := contDiff_id.prodMk contDiff_const
    exact hI.comp hParam.contDiffOn (fun a ha ↦ hCT (show (a,(0 : K)) ∈ A ×ˢ C from ⟨ha,hC0⟩))
  have hRead (a : R) (ha : a ∈ A) : P (F (lift a)) = a := by
    change f (lift a) = a
    rw [← hFirst (lift a) (hLift a ha).1]
    exact congrArg Prod.fst (d.right_inv (hCT ⟨ha,hC0⟩))
  have hConst (a : R) (ha : a ∈ A) (k : K) (hk : k ∈ C) :
      F (d.symm (a,k)) = F (d.symm (a,0)) := by
    let g : K → W := fun z ↦ F (d.symm (a,z))
    have hDer (z : K) (hz : z ∈ C) : HasFDerivAt g (0 : K →L[ℝ] W) z := by
      have htz : (a,z) ∈ d.target := hCT ⟨ha,hz⟩
      have hy := d.map_target htz
      have hFA := ((hF _ (hSub hy)).contDiffAt (hO.mem_nhds (hSub hy))).differentiableAt (by simp)
      have hIA := ((hI _ htz).contDiffAt (d.open_target.mem_nhds htz)).differentiableAt (by simp)
      have hAll : DifferentiableAt ℝ (F ∘ d.symm) (a,z) := hFA.comp (a,z) hIA
      have hh := hAll.hasFDerivAt.comp z (hasFDerivAt_prodMk_right a z)
      have he : (fderiv ℝ (F ∘ d.symm) (a,z)).comp
          (ContinuousLinearMap.inr ℝ R K) = 0 := by
        ext v
        exact hVert (a,z) htz v
      rw [he] at hh
      exact hh
    apply (convex_ball (0 : K) ε).is_const_of_fderivWithin_eq_zero
      (fun z hz ↦ (hDer z hz).differentiableAt.differentiableWithinAt) ?_ hk hC0
    intro z hz
    exact (hDer z hz).hasFDerivWithinAt.fderivWithin ((hC.uniqueDiffOn) z hz)
  refine ⟨P,U,A,lift,hU,hxU,fun _ hy ↦ hSub hy.1,hA,hAx,?_,hLift,hLiftC,?_,hRead⟩
  · change d.symm (f x,0) = x
    rw [← hd0,d.left_inv hdx]
  · intro y hy
    have hReadY := hFirst y hy.1
    change (d y).1 = P (F y) at hReadY
    have hY : (d y).1 ∈ A ∧ (d y).2 ∈ C := hy.2
    refine ⟨hReadY ▸ hY.1,?_⟩
    have hh := hConst (d y).1 hY.1 (d y).2 hY.2
    rw [← hReadY]
    change F y = F (d.symm ((d y).1,0))
    rw [← hh,Prod.mk.eta,d.left_inv hy.1]

end CannasHarness.Chapter28ActualConstantRankFiberBridge
