import CannasHarness.Chapter11HoferNativeBishopPositiveDepthActualMovingInterior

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

theorem same_positive_depth_actual_moving_jet_signed_window_raw
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Function.Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,V) j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt 𝓘(ℝ,E) p).target)
    (hd : 0<L.d) (η : ℝ) (hη : 0<η) :
    let x : P := (-(2*L.d),0)
    ∃ (W : NativeBishopActualProjectedC0Window (E:=E) j L.halfProjection L.halfHeight
      (fun _=>{q : P|q.1<0}) L.clampedHalfObservation x)
      (B : NativeBishopActualSmallSignedCRWindow W α X J η),
      (W.v x=L.v ((-L.d,0):P)) ∧
      ∀ᶠ n in atTop,
        let k := σ (L.τ n)
        let Z := nativeCayleyOriginalCenterPoint r (S.scale k) (S.center k)
        let y := (2:ℝ) • Z
        let T := nativeCayleyDiskChart r (S.scale k) (nativeCayleyRadialDir (S.center k))
        let a := fun q=>F.height (k+S.tail) (T (nativeBishopCayleyHalfScale q))-(F.boundaryHeight (k+S.tail)-A)
        let u := fun q=>F.projection (k+S.tail) (T (nativeBishopCayleyHalfScale q))
        let f := fun q=>W.chart (a q,u q)
        let C := nativeBishopActualChartCylindricalJ α X J W.chart
        y∈ball x B.domainRadius ∧ T (nativeBishopCayleyHalfScale y)=S.center k ∧
        (1/32:ℝ)≤‖fderiv ℝ (fun q=>(a q,j (u q))) y‖ ∧
        fderiv ℝ f y domainT=C (f y) (fderiv ℝ f y domainS) := by
  obtain ⟨W,B,hV,_,hJet,hP⟩ := L.true_positive_depth_window_contains_same_original_centers
    hr hj hEmb hInj hα hX hJ hJJ hJs hd η hη
  refine ⟨W,B,?_,?_⟩
  · have hx : ((-(2*L.d),0):P)∈nativeBishopClosedCayleyLeft :=
      show -(2*L.d)≤0 from neg_nonpos.mpr (mul_nonneg (by norm_num) hd.le)
    rw [hV _ hx]
    congr 1
    have he : ((-(2*L.d),0):P)=(2:ℝ) • ((-L.d,0):P) := by
      apply Prod.ext
      · change -(2*L.d)=2*(-L.d)
        ring
      · change (0:ℝ)=2*0
        ring
    rw [he,native_bishop_cayley_half_scale_twice]
  · filter_upwards [hP,B.same_actual_rows] with n hn hB
    exact ⟨hn.1,hn.2,hJet n,(hB.2.2.2 (L.halfMovingCenter n) hn.1).2.1⟩

#print axioms same_positive_depth_actual_moving_jet_signed_window_raw

