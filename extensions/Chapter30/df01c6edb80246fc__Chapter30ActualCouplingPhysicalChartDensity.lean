import CannasHarness.Chapter30ActualCouplingPhysicalBasis
import CannasHarness.Chapter30ActualCouplingChartAffineMatrix
import CannasHarness.Chapter30ActualTorusAmbientInverseChart

/-! On the actual original ambient inverse chart the original
Liouville density is exactly the native coupling-model chart
determinant, with the calibrated split basis and no scale factor. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Metric TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle

private theorem native_pullback_chain_at
    {E F G P Q T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace P] [ChartedSpace E P] [TopologicalSpace Q] [ChartedSpace F Q]
    [TopologicalSpace T] [ChartedSpace G T] {k : ℕ}
    (W : Form G T k) (f : P→Q) (g : Q→T) (p : P)
    (hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) f p)
    (hg : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,G) g (f p)) :
    Form.pullback (E:=E) (F:=G) (g∘f) W p =
      Form.pullback (E:=E) (F:=F) f (Form.pullback (E:=F) (F:=G) g W) p := by
  ext v
  simp only [Form.pullback,Function.comp_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [mfderiv_comp p hg hf]
  rfl

variable {K I : Type*} [Fintype K] [Fintype I] {n : ℕ}
  {Z M : Type*} [TopologicalSpace Z] [TopologicalSpace M] {c : ℝ}
local notation "EF" => EuclideanSpace ℝ K
local notation "Y" => I→ℝ
local notation "H" => EF×Y
local notation "V" => RealCoordinates (2*n)
local notation "IH" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "VB" => actualNativeVectorDomainBall Y c
local notation "N" => Z×VB
variable [ChartedSpace (EuclideanSpace ℝ K) Z] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ K) ∞ Z] [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]

theorem actual_book_torus_physical_chart_liouville_density (e : Fin (2*n)≃K⊕I) (U : Opens M)
    (d : Diffeomorph IH IV N U ∞) (w : SymplecticForm V M) (Ω : Form H N 2)
    (hΩ : Form.pullback (fun p : N => (d p:M)) w.form=Ω)
    (z₀ : Z) (t₀ : VB) (p : H) (hp : p∈(chartAt EF z₀).target×ˢ(VB:Set Y)) :
    bookLiouvilleOnActualChart w (actualBookAmbientTorusInverseChart e U d z₀ t₀)
      (bookActualTorusProductEuclideanCoordinates e p) =
      Real.sqrt (LinearMap.BilinForm.toMatrix (bookNativePhysicalSplitBasis e)
        (bookNativeCouplingTensorBilin (E:=H) (Form.inChart Ω (z₀,t₀) p))).det := by
  let L := bookActualTorusProductEuclideanCoordinates e
  let E₀ := actualBookNativeSplitMomentChart (F:=EF) VB z₀ t₀
  let f : N→M := fun q => (d q:M)
  let q : V := L p
  have he : p∈E₀.source := by
    rw [show E₀.source=_ from actual_book_native_split_chart_source VB z₀ t₀]
    exact hp
  have hE : ContMDiffAt IH IH ∞ E₀ p :=
    (actual_book_native_split_moment_chart_smooth (F:=EF) VB z₀ t₀).contMDiffAt
      (E₀.open_source.mem_nhds he)
  have hL : ContMDiffAt IV IH ∞ L.symm q :=
    ((L.symm : V→L[ℝ]H).contDiff.contMDiff : ContMDiff IV IH ∞ L.symm).contMDiffAt
  have hF : ContMDiff IH IV ∞ f := contMDiff_subtype_val.comp d.contMDiff
  have hpq : L.symm q=p := L.symm_apply_apply p
  let D : V→L[ℝ]H := mfderiv IV IH L.symm q
  have hLE : D=(L.symm : V→L[ℝ]H) := by
    change mfderiv IV IH L.symm q=_
    rw [mfderiv_eq_fderiv]
    exact (L.symm : V→L[ℝ]H).hasFDerivAt.fderiv
  have hFE : ContMDiffAt IH IV ∞ (f∘E₀) (L.symm q) := by
    rw [hpq]
    exact hF.contMDiffAt.comp p hE
  have ha : (actualBookAmbientTorusInverseChart e U d z₀ t₀ : V→M)=(f∘E₀)∘(L.symm : V→H) :=
    funext (actual_book_ambient_torus_inverse_chart_apply e U d z₀ t₀)
  have hP : Form.pullback (actualBookAmbientTorusInverseChart e U d z₀ t₀) w.form q =
      (Form.inChart Ω (z₀,t₀) p).compContinuousLinearMap (L.symm : V→L[ℝ]H) := by
    rw [ha,native_pullback_chain_at (E:=V) (F:=H) (G:=V) w.form (L.symm:V→H) (f∘E₀) q
      (hL.mdifferentiableAt (by simp)) (hFE.mdifferentiableAt (by simp))]
    let W (x : H) : H [⋀^Fin 2]→L[ℝ]ℝ := Form.pullback (f∘E₀) w.form x
    change (W (L.symm q)).compContinuousLinearMap D=_
    have hW : W p=Form.inChart Ω (z₀,t₀) p := by
      change Form.pullback (f∘E₀) w.form p=_
      rw [native_pullback_chain_at (E:=H) (F:=H) (G:=V) w.form E₀ f p
        (hE.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp)),hΩ,
        show E₀=(chartAt H (z₀,t₀)).symm from actual_book_native_split_moment_chart_eq_canonical z₀ t₀]
      rfl
    exact congrArg₂ (fun (A : H [⋀^Fin 2]→L[ℝ]ℝ) (T : V→L[ℝ]H) => A.compContinuousLinearMap T)
      ((congrArg W hpq).trans hW) hLE
  change Real.sqrt (bookLiouvilleSkew (bookLiouvilleStandardBasis n)
    (Form.pullback (actualBookAmbientTorusInverseChart e U d z₀ t₀) w.form q)).det=_
  rw [hP,←book_native_physical_split_basis_det]

#print axioms actual_book_torus_physical_chart_liouville_density
end CannasHarness.Smooth.Ch30BookCircle
