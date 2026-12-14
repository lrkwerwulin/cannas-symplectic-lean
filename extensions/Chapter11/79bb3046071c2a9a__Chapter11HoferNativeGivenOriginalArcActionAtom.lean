import CannasHarness.Chapter11HoferNativeOriginalHorizontalConcentrationFinite
import CannasHarness.Chapter11HoferNativeBishopAngleStieltjesActualCircleAtom

/-! Reusable exact joining lemma: the actual original oriented shrinking
arc of the *given* row sequence transfers its full limiting action to the
atom at the actual limiting centers for a weak source law of those same
rows. This can be applied after the strict-left limit has already been
selected, without selecting an unrelated reflected window. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 21500000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_limit_of_given_shrinking_arc_action_le_true_atom
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (m : ℕ→ℕ) (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (hScale : Tendsto ρ atTop (𝓝 0)) (ν : Measure P) [IsFiniteMeasure ν]
    (hWeak : nativeHoferCircleActionWeakLimit
      (fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection (m n))
        (nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (b n)))) ν)
    (p : P) (hCenter : Tendsto
      (fun n=>nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (b n)) 0) atTop (𝓝 p))
    {ε s : ℝ} (hε : 0≤ε) (hs : 0≤s)
    (hAction : Tendsto (fun n=>nativeHoferOriginalArcContactAction α (F.projection (m n))
      (nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (b n))) ε) atTop (𝓝 s)) :
    p∈nativeRoundBoundary r ∧ s≤ν.real {p} := by
  let e := fun n=>nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (b n))
  let μ := fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection (m n)) (e n)
  let C := fun n=>e n '' Icc (-ε) ε
  have hMeas (n : ℕ) := actual_native_bishop_original_circle_contact_measure F hr hα hX hJJ hPos
    (m n) (b n) (hρ n)
  have he (n : ℕ) := actual_native_bishop_original_Cayley_seam_arc_positive_orientation
    hr (hρ n) (nativeCayleyRadialDir (b n)) (native_cayley_radial_dir_unit _)
  have hP : p∈nativeRoundBoundary r :=
    (native_original_round_boundary_isClosed_isCompact hr).1.mem_of_tendsto hCenter
      (Eventually.of_forall (fun n=>(he n).2.1 (mem_univ 0)))
  have hCon : Tendsto (fun n=>μ n (C n)) atTop (𝓝 (ENNReal.ofReal s)) :=
    (ENNReal.tendsto_ofReal hAction).congr (fun n=>((hMeas n).2.2.2 ε hε).symm)
  have hSmall (d : ℝ) (hd : 0<d) : ∀ᶠ n in atTop,C n⊆closedBall p d := by
    have hDist : Tendsto (fun n=>dist (e n 0) p) atTop (𝓝 0) := by
      simpa only [dist_self] using hCenter.dist (tendsto_const_nhds (x:=p))
    have hWidth : Tendsto (fun n=>2*ρ n*ε) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul] using ((tendsto_const_nhds (x:=(2:ℝ))).mul hScale).mul
        (tendsto_const_nhds (x:=ε))
    have hSum : Tendsto (fun n=>2*ρ n*ε+dist (e n 0) p) atTop (𝓝 0) := by
      simpa only [add_zero] using hWidth.add hDist
    filter_upwards [hSum.eventually (Iio_mem_nhds hd)] with n hn
    rintro _ ⟨t,ht,rfl⟩
    have ht₀ : dist t 0≤ε := by rw [Real.dist_eq,sub_zero,abs_le]; exact ht
    have hSize : dist (e n t) (e n 0)≤2*ρ n*ε := 
      ((he n).2.2.1 t 0).trans (mul_le_mul_of_nonneg_left ht₀ (mul_nonneg (by norm_num) (hρ n).le))
    have hN : 2*ρ n*ε+dist (e n 0) p<d := hn
    exact mem_closedBall.mpr ((dist_triangle (e n t) (e n 0) p).trans
      ((add_le_add hSize (le_refl (dist (e n 0) p))).trans hN.le))
  have hAt : ENNReal.ofReal s≤ν {p} := by
    apply le_of_forall_lt
    intro q hq
    obtain ⟨t,hQt,hTs⟩ := exists_between hq
    exact hQt.trans_le (native_hofer_weak_limit_boundary_atom_of_shrinking_mass μ ν p C t
      (fun n=>(hMeas n).1) hWeak hSmall ((hCon.eventually (Ioi_mem_nhds hTs)).mono
        (fun _ hn=>(show t<_ from hn).le)))
  have hR := ENNReal.toReal_mono (measure_ne_top ν {p}) hAt
  rw [ENNReal.toReal_ofReal hs] at hR
  exact ⟨hP,hR⟩

#print axioms actual_native_bishop_limit_of_given_shrinking_arc_action_le_true_atom
end CannasHarness.Smooth.Ch11HoferNativeBubble

