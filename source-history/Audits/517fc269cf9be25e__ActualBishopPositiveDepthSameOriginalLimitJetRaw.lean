import CannasHarness.Chapter11HoferNativeBishopSamePositiveDepthOriginalJet

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter Metric Manifold Topology
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P} {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}

theorem actual_same_bounded_cayley_positive_depth_original_nonconstant_raw
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Function.Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,V) j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt 𝓘(ℝ,E) p).target)
    (hd : 0<L.d) :
    let x : P := (-L.d,0)
    let y : P := (-(2*L.d),0)
    let G := fun q : P=>L.g ((1/2:ℝ) • nativeBishopClosedCayleyRetract q)
    Tendsto (fun n=>
      let k := σ (L.τ n)
      let T := nativeCayleyDiskChart r (S.scale k) (nativeCayleyRadialDir (S.center k))
      let Z := nativeCayleyOriginalCenterPoint r (S.scale k) (S.center k)
      fderiv ℝ (fun q=>(F.height (k+S.tail) (T ((1/2:ℝ) • q))-
        (F.boundaryHeight (k+S.tail)-A),j (F.projection (k+S.tail) (T ((1/2:ℝ) • q))))) ((2:ℝ) • Z))
      atTop (𝓝 (fderiv ℝ G y)) ∧
    (1/32:ℝ)≤‖fderiv ℝ G y‖ ∧ ContDiffAt ℝ 1 L.g x ∧
    (1/16:ℝ)≤‖fderiv ℝ L.g x‖ ∧ ∃ z : P,z.1<0 ∧ L.g z≠L.g x :=
  L.actual_positive_depth_same_original_limit_nonconstant hr hj hEmb hInj hα hX hJ hJJ hJs hd

#print axioms actual_same_bounded_cayley_positive_depth_original_nonconstant_raw

