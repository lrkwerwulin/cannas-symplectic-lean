import CannasHarness.Chapter30ActualNativeOrientedLocalStokes
import CannasHarness.Chapter30ActualCechSmoothWeights

/-! Signed Stokes on the actual compact symplectically oriented native
manifold, integrating with its actual Liouville measure. The index set
is the original manifold, with a true finite subordinate partition
and sign-controlled coordinate neighborhoods constructed below. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Module
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30NativeVolume
open Ch30ActualTopWedge Ch30NativeChern Ch16LocalExteriorCalculus

section Linearity
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] {k : ℕ}

private theorem inChart_add_native (A B : Form E M k) (p : M) :
    Form.inChart (A+B) p = Form.inChart A p + Form.inChart B p := by
  funext y
  ext v
  rfl

private theorem d_native_add (A B : Form E M k) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    Form.exteriorDerivative (A+B) = Form.exteriorDerivative A + Form.exteriorDerivative B := by
  funext p
  let c := chartAt E p
  let y := c p
  have hy : y∈c.target := c.map_source (mem_chart_source _ _)
  let L := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p
  change (extDerivWithin (Form.inChart (A+B) p) c.target y).compContinuousLinearMap L = _
  rw [inChart_add_native,extDerivWithin_add (c.open_target.uniqueDiffWithinAt hy)
    (((hA p) y hy).differentiableWithinAt (by simp))
    (((hB p) y hy).differentiableWithinAt (by simp))]
  ext v
  rfl

private theorem inChart_zero_native (p : M) :
    Form.inChart (0:Form E M k) p = Function.const E 0 := by
  funext y
  ext v
  rfl

private theorem d_native_zero : Form.exteriorDerivative (0:Form E M k)=0 := by
  funext p
  let c := chartAt E p
  let y := c p
  have hy : y∈c.target := c.map_source (mem_chart_source _ _)
  change (extDerivWithin (Form.inChart (0:Form E M k) p) c.target y).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p)=0
  rw [inChart_zero_native]
  have hz : extDerivWithin (Function.const E (0:E [⋀^Fin k]→L[ℝ]ℝ)) c.target y=0 := by
    unfold extDerivWithin
    rw [fderivWithin_of_mem_nhds (c.open_target.mem_nhds hy),fderiv_const]
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=k) ℝ E ℝ).map_zero
  rw [hz]
  ext v
  rfl

private theorem d_native_finsetSum {ι : Type*} (s : Finset ι) (A : ι→Form E M k)
    (hA : ∀ i∈s,(A i).IsSmooth) :
    (∑ i∈s,A i).IsSmooth ∧
      Form.exteriorDerivative (∑ i∈s,A i)= ∑ i∈s,Form.exteriorDerivative (A i) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun p => by rw [inChart_zero_native]; exact contDiffOn_const,d_native_zero⟩
  | cons i s hi IH =>
    have hi' := hA i (Finset.mem_cons_self _ _)
    obtain ⟨hs,hd⟩ := IH (fun j hj => hA j (Finset.mem_cons_of_mem hj))
    rw [Finset.sum_cons,Finset.sum_cons,d_native_add _ _ hi' hs,hd]
    exact ⟨fun p => by rw [inChart_add_native]; exact (hi' p).add (hs p),rfl⟩

variable [IsManifold 𝓘(ℝ,E) ∞ M]

private theorem native_scalar_form_smooth (ρ : M→ℝ) (hρ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ ρ)
    (A : Form E M k) (hA : A.IsSmooth) : Form.IsSmooth (fun x=>ρ x • A x) := by
  intro p
  let c := chartAt E p
  have hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hρ' : ContDiffOn ℝ ∞ (ρ ∘ c.symm) c.target :=
    (hρ.comp_contMDiffOn hc).contDiffOn
  have heq : Form.inChart (fun x=>ρ x • A x) p =
      (fun y=>(ρ (c.symm y)) • Form.inChart A p y) := by
    funext y
    ext v
    rfl
  rw [heq]
  exact hρ'.smul (hA p)
end Linearity

section Compact
variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
variable [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

theorem actual_oriented_native_compact_stokes
    (hdeg : k+1=2*n) (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (A : Form ES M k) (hA : A.IsSmooth) :
    actualOrientedTopIntegral w η (actualFormDegreeCast hdeg (Form.exteriorDerivative A))=0 := by
  classical
  let c : M→OpenPartialHomeomorph M ES := chartAt ES
  let a := actualSignedLiouvilleInChart w
  let s := fun p : M => if 0 < a p (c p p) then (1:ℝ) else -1
  let U := fun p : M => (c p).target ∩ (fun y => s p * a p y) ⁻¹' Ioi 0
  let W := fun p : M => (c p).symm '' U p
  have hT (p : M) : U p⊆(c p).target := inter_subset_left
  have hU (p : M) : IsOpen (U p) :=
    (continuousOn_const.mul (actual_signed_liouville_chart_continuousOn w p)).isOpen_inter_preimage
      (c p).open_target isOpen_Ioi
  have hW (p : M) : IsOpen (W p) :=
    (c p).isOpen_image_symm_of_subset_target (hU p) (hT p)
  have hP (p : M) : p∈W p := by
    have hp : p∈(c p).source := mem_chart_source _ _
    have hq := (c p).map_source hp
    refine ⟨c p p,⟨hq,?_⟩,(c p).left_inv hp⟩
    have hn := actual_signed_liouville_chart_ne_zero w p _ hq
    change 0 < s p * a p (c p p)
    by_cases h : 0<a p (c p p)
    · simp [s,h]
    · simp only [s,if_neg h,neg_mul,one_mul,neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt h) hn
  have hS (p : M) (y : ES) (hy : y∈U p) : |a p y|=s p * a p y := by
    have h : 0<s p*a p y := hy.2
    by_cases hp : 0<a p (c p p)
    · simp only [s,if_pos hp,one_mul] at h ⊢
      exact abs_of_pos h
    · simp only [s,if_neg hp,neg_mul,one_mul,neg_pos] at h
      simpa [s,hp] using abs_of_neg h
  obtain ⟨ρ⟩ := exists_book_native_cech_smooth_weights (E:=ES) W hW (fun p=>⟨p,hP p⟩)
  let A' : M→Form ES M k := fun p x=>ρ.weight p x • A x
  have hA' (p : M) : (A' p).IsSmooth := native_scalar_form_smooth _ (ρ.smooth p) A hA
  have hSum : (∑ p∈ρ.keys,A' p)=A := by
    funext x
    simp only [Finset.sum_apply,A',←Finset.sum_smul,ρ.sum_one,one_smul]
  have hD (p : M) :
      (actualFormDegreeCast hdeg (Form.exteriorDerivative (A' p))).IsSmooth :=
    actual_form_degree_cast_smooth hdeg _ (exteriorDerivative_isSmooth _ (hA' p))
  have hD0 (p : M) :
      actualOrientedTopIntegral w η (actualFormDegreeCast hdeg (Form.exteriorDerivative (A' p)))=0 := by
    apply actual_oriented_native_compact_chart_stokes hdeg w η (A' p) (hA' p) p
      (U p) (hU p) (hT p) (tsupport (ρ.weight p)) (HasCompactSupport.of_compactSpace _) (ρ.topSupport p)
      _ (s p) (hS p)
    intro x hx
    change ρ.weight p x • A x=0
    rw [image_eq_zero_of_notMem_tsupport hx,zero_smul]
  have hDer := (d_native_finsetSum ρ.keys A' (fun p _=>hA' p)).2
  rw [←hSum,hDer,actual_form_degree_cast_finsetSum,
    actual_oriented_top_integral_finsetSum _ _ _ _ (fun p _=>hD p)]
  simp only [hD0,Finset.sum_const_zero]

/-- Any smooth rank-one reduced reference can use the same actual
signed operator, so its total signed integral cannot change by a
genuine exact term. The k=0 case is included for 2-dimensional Q. -/
theorem actual_oriented_top_integral_exact_add
    (hdeg : k+1=2*n) (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (V : Form ES M (2*n)) (hV : V.IsSmooth)
    (A : Form ES M k) (hA : A.IsSmooth) :
    actualOrientedTopIntegral w η (V + actualFormDegreeCast hdeg (Form.exteriorDerivative A)) =
      actualOrientedTopIntegral w η V := by
  let D := actualFormDegreeCast hdeg (Form.exteriorDerivative A)
  have hD : D.IsSmooth := actual_form_degree_cast_smooth hdeg _
    (exteriorDerivative_isSmooth A hA)
  have hr (x : M) : actualOrientedTopRatio w (V+D) x =
      actualOrientedTopRatio w V x + actualOrientedTopRatio w D x := by
    change (V x (actualLiouvilleOrderedBasis n)+D x (actualLiouvilleOrderedBasis n)) /
      actualOriginalSmoothSymplecticVolume w x (actualLiouvilleOrderedBasis n) = _
    exact add_div _ _ _
  change actualOrientedTopIntegral w η (V+D)=_
  unfold actualOrientedTopIntegral
  rw [funext hr, integral_add (actual_oriented_top_integrable w η V hV)
    (actual_oriented_top_integrable w η D hD)]
  change actualOrientedTopIntegral w η V + actualOrientedTopIntegral w η D=_
  rw [actual_oriented_native_compact_stokes hdeg w η A hA,add_zero]
  rfl
end Compact

#print axioms actual_oriented_native_compact_stokes
#print axioms actual_oriented_top_integral_exact_add
end CannasHarness.Smooth.Ch30NativeVolume
