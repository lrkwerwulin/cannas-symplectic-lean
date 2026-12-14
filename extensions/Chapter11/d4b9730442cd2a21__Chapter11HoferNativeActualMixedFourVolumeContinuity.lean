import CannasHarness.Chapter11HoferNativeActualContinuousFamilySpatialJets

/-! The actual contact-induced symplectic four-volume of the
ordered pair of lifted parameter frames is continuous along
a genuine collision branch, whether or not nearby disks are CR. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15500000
set_option synthInstance.maxHeartbeats 1150000
noncomputable section
open Set Function Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace CannasHarness.Smooth.Ch11HoferNativeIntersection
open Ch11HoferEnergy Ch11HoferNativeBubble Ch16LocalExteriorCalculus Ch30ActualTopWedge
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "P" => CylinderModel
local notation "V" => (ℝ×E)
local notation "S" => (Fin 2×Bool)
local notation "IP" => 𝓘(ℝ,P)
local notation "ITP" => 𝓘(ℝ,ℝ×P)
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

def nativeHoferActualMixedTimeFrame (a b : ℝ×P→ℝ) (u v : ℝ×P→M)
    (t : ℝ) (q : P×P) : S→V :=
  nativeHoferActualTwoLiftedDiskTangentFrame (E:=E) (fun z=>a (t,z)) (fun z=>u (t,z)) q.1
    (fun z=>b (t,z)) (fun z=>v (t,z)) q.2

def nativeHoferActualMixedTimeFourVolume (α : Form E M 1) (a b : ℝ×P→ℝ) (u v : ℝ×P→M)
    (t : ℝ) (q : P×P) : ℝ :=
  actualNormalizedPairedTopWedge
    (nativeHoferActualSymplectizationTangentPairing α (a (t,q.1)) (u (t,q.1)))
    (nativeHoferActualMixedTimeFrame a b u v t q)

theorem native_hofer_actual_moving_collision_four_volume_continuousOn
    (α : Form E M 1) (hα : α.IsSmooth) {N : Set ℝ} {W₁ W₂ : Set (ℝ×P)}
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (a b : ℝ×P→ℝ) (u v : ℝ×P→M)
    (ha : ContDiffOn ℝ ∞ a W₁) (hb : ContDiffOn ℝ ∞ b W₂)
    (hu : ContMDiffOn ITP IE ∞ u W₁) (hv : ContMDiffOn ITP IE ∞ v W₂)
    (γ : ℝ→P×P) (hγ : ContinuousOn γ N)
    (h₁ : ∀ t∈N,(t,(γ t).1)∈W₁) (h₂ : ∀ t∈N,(t,(γ t).2)∈W₂)
    (hSame : ∀ t∈N,(a (t,(γ t).1),u (t,(γ t).1))=(b (t,(γ t).2),v (t,(γ t).2))) :
    ContinuousOn (fun t=>nativeHoferActualMixedTimeFourVolume α a b u v t (γ t)) N := by
  let p₁ : ℝ→ℝ×P := fun t=>(t,(γ t).1)
  let p₂ : ℝ→ℝ×P := fun t=>(t,(γ t).2)
  let F : ℝ→S→V := fun t=>nativeHoferActualMixedTimeFrame a b u v t (γ t)
  let H : ℝ→LinearMap.BilinForm ℝ V := fun t=>
    nativeHoferActualSymplectizationTangentPairing α (a (p₁ t)) (u (p₁ t))
  have hp₁ : ContinuousOn p₁ N := continuousOn_id.prodMk hγ.fst
  have hp₂ : ContinuousOn p₂ N := continuousOn_id.prodMk hγ.snd
  let D₁ : P→ℝ→V := fun e t=>nativeHoferActualLiftedDiskDifferential (E:=E)
    (fun z=>a (t,z)) (fun z=>u (t,z)) (γ t).1 e
  let D₂ : P→ℝ→V := fun e t=>nativeHoferActualLiftedDiskDifferential (E:=E)
    (fun z=>b (t,z)) (fun z=>v (t,z)) (γ t).2 e
  have hL (e : P) : ContinuousOn (fun t=>(D₁ e t).1) N ∧
      ContinuousOn (fun t=>(⟨u (p₁ t),(D₁ e t).2⟩ : TB)) N :=
    native_hofer_actual_moving_path_spatial_lift_column_continuousOn hW₁ a u ha hu p₁ hp₁ h₁ e
  have hR₀ (e : P) : ContinuousOn (fun t=>(D₂ e t).1) N ∧
      ContinuousOn (fun t=>(⟨v (p₂ t),(D₂ e t).2⟩ : TB)) N :=
    native_hofer_actual_moving_path_spatial_lift_column_continuousOn hW₂ b v hb hv p₂ hp₂ h₂ e
  have hR (e : P) : ContinuousOn (fun t=>(D₂ e t).1) N ∧
      ContinuousOn (fun t=>(⟨u (p₁ t),(D₂ e t).2⟩ : TB)) N := by
    refine ⟨(hR₀ e).1,(hR₀ e).2.congr ?_⟩
    intro t ht
    exact congrArg (fun p : M=>(⟨p,(D₂ e t).2⟩ : TB)) (congrArg Prod.snd (hSame t ht))
  have hFrame (i : S) : ContinuousOn (fun t=>(F t i).1) N ∧
      ContinuousOn (fun t=>(⟨u (p₁ t),(F t i).2⟩ : TB)) N := by
    rcases i with ⟨k,i⟩
    by_cases hk : k=0
    · cases i
      · simpa [F,nativeHoferActualMixedTimeFrame,nativeHoferActualTwoLiftedDiskTangentFrame,
          nativeHoferTwoOrderedPlaneFrame,hk,D₁] using hL domainS
      · simpa [F,nativeHoferActualMixedTimeFrame,nativeHoferActualTwoLiftedDiskTangentFrame,
          nativeHoferTwoOrderedPlaneFrame,hk,D₁] using hL domainT
    · cases i
      · simpa [F,nativeHoferActualMixedTimeFrame,nativeHoferActualTwoLiftedDiskTangentFrame,
          nativeHoferTwoOrderedPlaneFrame,hk,D₂] using hR domainS
      · simpa [F,nativeHoferActualMixedTimeFrame,nativeHoferActualTwoLiftedDiskTangentFrame,
          nativeHoferTwoOrderedPlaneFrame,hk,D₂] using hR domainT
  have hEval₁ (i : S) : ContinuousOn (fun t=>Form.eval₁ α (u (p₁ t)) (F t i).2) N :=
    (native_horizontal_covector_value_continuous α hα).comp_continuousOn (hFrame i).2
  have hEval₂ (i j : S) : ContinuousOn
      (fun t=>Form.eval₂ (Form.exteriorDerivative α) (u (p₁ t)) (F t i).2 (F t j).2) N := by
    intro t ht
    exact native_bubble_two_form_tangent_limit _ (exteriorDerivative_isSmooth α hα)
      (fun s=>u (p₁ s)) (fun s=>(F s i).2) (fun s=>(F s j).2) (u (p₁ t)) (F t i).2 (F t j).2
      ((hFrame i).2 t ht) ((hFrame j).2 t ht)
  have hH (i j : S) : ContinuousOn (fun t=>H t (F t i) (F t j)) N := by
    have hA₀ := ha.continuousOn.comp hp₁ h₁
    have hExpr := (Real.continuous_exp.comp_continuousOn hA₀).mul ((((hFrame i).1.mul (hEval₁ j)).sub
      ((hFrame j).1.mul (hEval₁ i))).add (hEval₂ i j))
    exact hExpr.congr (fun t _=>native_hofer_actual_symplectization_tangent_pairing_apply α
      (a (p₁ t)) (u (p₁ t)) (F t i) (F t j))
  change ContinuousOn (fun t=>actualNormalizedPairedTopWedge (H t) (F t)) N
  simp only [actual_normalized_paired_top_wedge_sum]
  refine continuousOn_const.mul (continuousOn_finsetSum _ (fun σ _=>?_))
  exact (continuousOn_finsetProd _ (fun i _=>hH (σ (i,false)) (σ (i,true)))).const_smul (Equiv.Perm.sign σ)

#print axioms native_hofer_actual_moving_collision_four_volume_continuousOn
end CannasHarness.Smooth.Ch11HoferNativeIntersection
