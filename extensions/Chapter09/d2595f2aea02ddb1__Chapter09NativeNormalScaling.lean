import CannasHarness.Chapter09GeneralNormalNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NativeNormalScaling
open Ch09GeneralNormalFrames Ch09GeneralNormalTrivialization Ch09GeneralNormalAtlas
open Ch09GeneralNormalNative
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Actual fibrewise scalar multiplication on the original normal
subspace of N times TM, not an action postulated on a new topology. -/
def scale (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (t : ℝ) (n : OrthogonalNormalBundle S g) : OrthogonalNormalBundle S g :=
  orthogonalNormalPoint n.1.1 (t • (⟨(show E from n.1.2.snd),n.2.2⟩ :
    orthogonalNormalFiber S g n.1.1))

omit [T2Space M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem scale_one (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (n : OrthogonalNormalBundle S g) : scale S g 1 n=n := by
  simp only [scale,one_smul]
  exact normalPoint_eta S g n

omit [T2Space M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem scale_zero (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (n : OrthogonalNormalBundle S g) :
    scale S g 0 n=orthogonalNormalPoint n.1.1 0 := by
  simp only [scale,zero_smul]

omit [T2Space M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem scale_normalPoint (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (t : ℝ) (p : N) (v : orthogonalNormalFiber S g p) :
    scale S g t (orthogonalNormalPoint p v)=orthogonalNormalPoint p (t•v) := rfl

omit [T2Space M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem scale_mul (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (s t : ℝ) (n : OrthogonalNormalBundle S g) :
    scale S g s (scale S g t n)=scale S g (s*t) n := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  apply Bundle.TotalSpace.ext
  · rfl
  exact heq_of_eq (smul_smul s t (show E from n.1.2.snd))

omit [T2Space M] in
theorem forward_scale (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (d : Data S g p) (n : OrthogonalNormalBundle S g) (hn : n.1.1∈d.domain)
    (t : ℝ) :
    forward S g p (scale S g t n)=(n.1.1,t•(forward S g p n).2) := by
  let v : orthogonalNormalFiber S g n.1.1 := ⟨(show E from n.1.2.snd),n.2.2⟩
  have he : orthogonalNormalPoint n.1.1 v=n := normalPoint_eta S g n
  have hf : forward S g p n=(n.1.1,(fiberEquiv S g p d n.1.1 hn).symm v) := by
    exact (congrArg (forward S g p) he).symm.trans
      (forward_normal_point S g p d n.1.1 hn v)
  change forward S g p (orthogonalNormalPoint n.1.1 (t•v))=_
  rw [forward_normal_point S g p d n.1.1 hn,hf]
  simp only [map_smul]

omit [T2Space M] in
theorem inverse_scaled_coordinates (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (p : N) (d : Data S g p)
    (n : OrthogonalNormalBundle S g) (hn : n.1.1∈d.domain) (t : ℝ) :
    inverse S g p d (n.1.1,t•(forward S g p n).2)=scale S g t n := by
  rw [←forward_scale S g p d n hn t]
  exact inverse_forward S g p d (scale S g t n) hn

/-- Actual jointly C-infinity scalar multiplication in the already
proved native normal atlas; both the base and scalar are allowed to vary. -/
theorem scale_smooth (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    letI := nativeAtlas S g
    ContMDiff ((IR).prod IE) IE ∞ (fun z : ℝ×OrthogonalNormalBundle S g=>scale S g z.1 z.2) := by
  letI := nativeAtlas S g
  letI := native_manifold S g
  rintro ⟨t,n⟩
  let p := n.1.1
  let d := data S g p
  have hn : n.1.1∈d.domain := d.center
  let C := fixedNormal S g p
  let f : ℝ×OrthogonalNormalBundle S g→N×C :=
    fun z=>(z.2.1.1,z.1•(forward S g p z.2).2)
  have hB : ContMDiffAt ((IR).prod IE) IF ∞
      (fun z : ℝ×OrthogonalNormalBundle S g=>z.2.1.1) (t,n) :=
    ContMDiffAt.comp (f := fun z : ℝ×OrthogonalNormalBundle S g=>z.2)
      (g := fun a : OrthogonalNormalBundle S g=>a.1.1) (t,n)
      (native_projection_smooth S g n) (contMDiffAt_snd (I := IR) (J := IE))
  have hF := (forward_native_smoothAt S g p n hn).comp (t,n)
    (contMDiffAt_snd (I := IR) (J := IE))
  have hf : ContMDiffAt ((IR).prod IE) ((IF).prod 𝓘(ℝ,C)) ∞ f (t,n) :=
    hB.prodMk (contMDiffAt_fst.smul hF.snd)
  have hi := inverse_native_smoothAt S g p (f (t,n)) hn
  apply (hi.comp (t,n) hf).congr_of_eventuallyEq
  have hN : ∀ᶠ z : ℝ×OrthogonalNormalBundle S g in 𝓝 (t,n),z.2.1.1∈d.domain :=
    hB.continuousAt (d.open_domain.mem_nhds hn)
  filter_upwards [hN] with z hz
  exact (inverse_scaled_coordinates S g p d z.2 hz z.1).symm

#print axioms scale_one
#print axioms scale_zero
#print axioms scale_normalPoint
#print axioms scale_mul
#print axioms forward_scale
#print axioms inverse_scaled_coordinates
#print axioms scale_smooth
end CannasHarness.Smooth.Ch09NativeNormalScaling
