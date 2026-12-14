import CannasHarness.Chapter11HoferNativeBishopOriginalCircleContactMeasure
import CannasHarness.Chapter11HoferNativeBishopLocalWeakMeasureAtom

/-! Atom on the original source circle, not on the Cayley parameter line
or the target filling. The measure is the actual positive contact action,
and the limit is supplied rather than assumed to exist in the family. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1450000
noncomputable section
open Set Filter Function Manifold Metric Topology MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}
namespace NativeBishopActualRegularOriginWindow

theorem actual_same_positive_depth_weak_original_boundary_action_has_atom
    (B : NativeBishopActualRegularOriginWindow L U)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hd : 0<L.d) :
    ∃ R>0,∃ (n₀ : ℕ) (ψ : ℕ→ℕ) (g : P→W) (Dg : P→P→L[ℝ]W),
      ∃ ε>0,ε<R/128 ∧ ∃ η>0,
      let m := fun n=>σ (L.τ (ψ n+n₀))
      let ρ := fun n=>S.scale (m n)
      let e := fun n=>nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (S.center (m n)))
      let μ := fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection (m n+S.tail)) (e n)
      let a := fun z=>(B.originChart (g z)).1
      let c₀ := ∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS
      NativeHoferCRFixedWindowC1Limit (0:P) (R/128) (closedBall (0:W) B.δ) B.speed.toNNReal
        (fun n=>nativeHoferEvenOddExtension (B.originCoordinates (n+n₀))) ψ g Dg ∧
      StrictMono (fun n=>m n+S.tail) ∧
      EqOn (fun z=>B.originChart (g z)) L.trueOriginCayleyLimit
        (closedBall (0:P) (R/128)∩nativeBishopClosedCayleyLeft) ∧
      2*ε*η≤c₀ ∧
      (∀ n,IsFiniteMeasure (μ n) ∧ μ n (nativeRoundBoundary r)ᶜ=0 ∧
        (∀ p : P,μ n {p}=0)) ∧
      (∀ (s : ℕ→ℕ),StrictMono s→∀ ν : Measure P,IsFiniteMeasure ν→
        nativeHoferCircleActionWeakLimit (fun n=>μ (s n)) ν→
        (∀ p : P,Tendsto (fun n=>e (s n) 0) atTop (𝓝 p)→
          p∈nativeRoundBoundary r ∧ ENNReal.ofReal c₀≤ν {p} ∧ 0<ν {p}) ∧
        ∃ p∈nativeRoundBoundary r,∃ v : ℕ→ℕ,StrictMono v ∧
          Tendsto (fun n=>e (s (v n)) 0) atTop (𝓝 p) ∧ ENNReal.ofReal c₀≤ν {p} ∧ 0<ν {p}) := by
  obtain ⟨R,hR,n₀,ψ,g,Dg,ε,hε,hεR,η,hη,hG,hOrig,hExact,hρ,hArc,hAction,hLower,_⟩ :=
    B.actual_same_positive_depth_shrinking_original_seam_arcs_positive_contact_action
      hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hd
  let m := fun n=>σ (L.τ (ψ n+n₀))
  let ρ := fun n=>S.scale (m n)
  let e := fun n=>nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (S.center (m n)))
  let C := fun n=>e n '' Icc (-ε) ε
  let a := fun z=>(B.originChart (g z)).1
  let c₀ := ∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS
  let μ := fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection (m n+S.tail)) (e n)
  have hPos := native_bishop_strict_actual_contact_positivity_nonnegative α J hStrict
  have hMeasures (n : ℕ) := actual_native_bishop_original_circle_contact_measure F hr hα hX hJJ
    hPos (m n+S.tail) (S.center (m n)) (S.scale_pos (m n))
  have hPoint (n : ℕ) : e n 0∈nativeRoundBoundary r := (hArc n).2.1 (mem_univ 0)
  have hMass : Tendsto (fun n=>μ n (C n)) atTop (𝓝 (ENNReal.ofReal c₀)) := by
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hAction).congr (fun n=>?_ )
    exact ((hMeasures n).2.2.2 ε hε.le).symm
  have hClosed : IsClosed (nativeRoundBoundary r) := (native_original_round_boundary_isClosed_isCompact hr).1
  have hCompact : IsCompact (nativeRoundBoundary r) := (native_original_round_boundary_isClosed_isCompact hr).2
  have hPositive : 0<ENNReal.ofReal c₀ :=
    ENNReal.ofReal_pos.mpr ((show 0<2*ε*η by positivity).trans_le hLower)
  have hAt (s : ℕ→ℕ) (hs : StrictMono s) (ν : Measure P) [IsFiniteMeasure ν]
      (hW : nativeHoferCircleActionWeakLimit (fun n=>μ (s n)) ν)
      (p : P) (hP : Tendsto (fun n=>e (s n) 0) atTop (𝓝 p)) :
      p∈nativeRoundBoundary r ∧ ENNReal.ofReal c₀≤ν {p} ∧ 0<ν {p} := by
    have hp := hClosed.mem_of_tendsto hP (Eventually.of_forall (fun n=>hPoint (s n)))
    have hZ (δ : ℝ) (hδ : 0<δ) : ∀ᶠ n in atTop,C (s n)⊆closedBall p δ := by
      have hx : Tendsto (fun n=>4*ε*ρ (s n)) atTop (𝓝 0) := by
        have hρ₁ : Tendsto ρ atTop (𝓝 0) := hρ
        have hρ₂ : Tendsto (fun n=>ρ (s n)) atTop (𝓝 0) := hρ₁.comp hs.tendsto_atTop
        simpa only [mul_zero] using
          (tendsto_const_nhds (x:=4*ε)).mul hρ₂
      have hp' : Tendsto (fun n=>dist (e (s n) 0) p) atTop (𝓝 0) := by
        simpa only [dist_self] using hP.dist (tendsto_const_nhds (x:=p))
      have hε0 : (0:ℝ)∈Icc (-ε) ε := ⟨neg_nonpos.mpr hε.le,hε.le⟩
      have hTotal : Tendsto (fun n=>4*ε*ρ (s n)+dist (e (s n) 0) p)
          atTop (𝓝 0) := by simpa only [add_zero] using hx.add hp'
      filter_upwards [hTotal.eventually (Iio_mem_nhds hδ)] with n hn
      rintro _ ⟨t,ht,rfl⟩
      have hD : dist (e (s n) t) (e (s n) 0)≤4*ε*ρ (s n) :=
        (hArc (s n)).2.2.1 t ht 0 hε0
      have hn' : 4*ε*ρ (s n)+dist (e (s n) 0) p<δ := hn
      exact mem_closedBall.mpr ((dist_triangle (e (s n) t) (e (s n) 0) p).trans
        ((add_le_add hD (le_refl (dist (e (s n) 0) p))).trans hn'.le))
    have hLo : ENNReal.ofReal c₀≤ν {p} := by
      apply le_of_forall_lt
      intro d hd'
      obtain ⟨q,hdq,hq⟩ := exists_between hd'
      exact hdq.trans_le (native_hofer_weak_limit_boundary_atom_of_shrinking_mass
        (fun n=>μ (s n)) ν p (C∘s) q (fun n=>(hMeasures (s n)).1) hW hZ
        (((hMass.comp hs.tendsto_atTop).eventually (Ioi_mem_nhds hq)).mono fun _ hn=>
          (show q< _ from hn).le))
    exact ⟨hp,hLo,hPositive.trans_le hLo⟩
  refine ⟨R,hR,n₀,ψ,g,Dg,ε,hε,hεR,η,hη,hG,hOrig,hExact,hLower,
    fun n=>⟨(hMeasures n).1,(hMeasures n).2.1,(hMeasures n).2.2.1⟩,?_⟩
  intro s hs ν hn hW
  letI := hn
  refine ⟨hAt s hs ν hW,?_⟩
  obtain ⟨p,hp,v,hv,hPL⟩ := hCompact.tendsto_subseq (fun n=>hPoint (s n))
  have hW' : nativeHoferCircleActionWeakLimit (fun n=>μ (s (v n))) ν :=
    fun f hf hf₀ hf₁=>(hW f hf hf₀ hf₁).comp hv.tendsto_atTop
  have hatom := hAt (s∘v) (hs.comp hv) ν hW' p hPL
  exact ⟨p,hp,v,hv,hPL,hatom.2⟩

end NativeBishopActualRegularOriginWindow
#print axioms NativeBishopActualRegularOriginWindow.actual_same_positive_depth_weak_original_boundary_action_has_atom
end CannasHarness.Smooth.Ch11HoferNativeBubble

