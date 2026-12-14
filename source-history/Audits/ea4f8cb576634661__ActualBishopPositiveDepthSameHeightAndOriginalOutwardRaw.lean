import CannasHarness.Chapter11HoferNativeBishopSamePositiveDepthActualOriginOutward

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
noncomputable section
open Set Filter Metric Manifold Topology
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P} {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}

theorem actual_same_positive_depth_real_height_and_original_outward_jet_raw
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff IE 𝓘(ℝ,V) ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Function.Injective (mfderiv IE 𝓘(ℝ,V) j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hd : 0<L.d) :
    (L.g ((-L.d,0):P)).1<A ∧ (L.g (0:P)).1=A ∧
    ∃ ε>0,∃ η>0,∀ᶠ n in atTop,
      let k := σ (L.τ n)
      let T := nativeCayleyDiskChart r (S.scale k) (nativeCayleyRadialDir (S.center k))
      let p := T (0:P)
      ε≤F.boundaryHeight (k+S.tail)-F.height (k+S.tail) (S.center k) ∧ p∈nativeRoundBoundary r ∧
      η≤(fderiv ℝ (fun q=>F.height (k+S.tail) (T q)-(F.boundaryHeight (k+S.tail)-A)) (0:P)) domainS ∧
      η/(S.scale k)≤fderiv ℝ (F.height (k+S.tail)) p (r⁻¹ • p) := by
  obtain ⟨hG,hRows⟩ := L.actual_bounded_Cayley_same_positive_depth_original_gap_and_seam_outward
    hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hd
  exact ⟨sub_pos.mp hG,(L.same_seam 0 rfl).1,hRows⟩

#print axioms actual_same_positive_depth_real_height_and_original_outward_jet_raw

