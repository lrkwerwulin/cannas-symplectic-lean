import CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Module
namespace CannasHarness.Chapter28ActualCompactShearFixes
open LinearMap (BilinForm)
open CannasHarness.Chapter28ActualOrbitSymplecticSubspace

variable {H E:Type} [Group H] [TopologicalSpace H] [CompactSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual powers of a putative shear along one vector have
unbounded growth unless its increment is zero. Boundedness comes
from continuity and compactness of the genuine parameter space. -/
theorem actualCompactPowerShear_fixes
    (R:H→*(E≃L[ℝ]E)) (x:E) (hx:Continuous (fun h:H↦R h x))
    (g:H) (hS:R g (R g x-x)=R g x-x) :
    R g x=x := by
  let d := R g x-x
  have hr : R g x=x+d := by dsimp only [d]; abel_nf
  have hP (n:ℕ) : R (g^n) x=x+n • d := by
    induction n with
    | zero =>
      simp only [pow_zero,map_one,zero_nsmul,add_zero]
      rfl
    | succ n ih =>
      rw [pow_succ',map_mul]
      change R g (R (g^n) x)=_
      rw [ih,map_add,map_nsmul,hS,hr,succ_nsmul]
      abel_nf
  have hK : IsCompact (range (fun h:H↦R h x)) := isCompact_range hx
  obtain ⟨B,hB⟩ := hK.isBounded.exists_norm_le
  by_contra hn
  have hd : d≠0 := sub_ne_zero.mpr hn
  have hpos : 0<‖d‖ := norm_pos_iff.mpr hd
  obtain ⟨n,hn⟩ := exists_nat_gt ((B+‖x‖)/‖d‖)
  have hLarge : B+‖x‖<(n:ℝ)*‖d‖ := (div_lt_iff₀ hpos).mp hn
  have hN := hB _ (mem_range_self (g^n))
  change ‖R (g^n) x‖≤B at hN
  have hAux : n • d=R (g^n) x-x := by rw [hP]; abel_nf
  have hBound : ‖n • d‖≤B+‖x‖ := by
    rw [hAux]
    exact (norm_sub_le _ _).trans (add_le_add hN le_rfl)
  rw [←Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hBound
  exact (not_lt_of_ge hBound) hLarge

variable [FiniteDimensional ℝ E]
local notation U "ᵒ[" B "]" => Submodule.orthogonalBilin B U

/-- For this very symplectic summand W, the remaining symplectic
orthogonal is fixed under the actual compact representation. There
is no supplied complementary fixed summand: U⊂W⊥, the form says
(ρ−1)W⊥⊂U, and the orbit tangent U is fixed. -/
theorem actualCompactSymplecticComplement_fixes
    (R:H→*(E≃L[ℝ]E)) (hR:∀x:E,Continuous (fun h:H↦R h x))
    (B:BilinForm ℝ E) (hAlt:B.IsAlt) (U W:Submodule ℝ E)
    (hSplit:U⊔W=Uᵒ[B]) (hW:(B.restrict W).Nondegenerate)
    (hFixed:∀ (g:H) (u:E),u∈U→R g u=u)
    (hWInv:∀ (g:H) (w:E),w∈W→R g w∈W)
    (hPres:∀ (g:H) (x y:E),B (R g x) (R g y)=B x y) :
    IsCompl W (Wᵒ[B]) ∧ ∀ (g:H) (x:E),x∈Wᵒ[B]→R g x=x := by
  let Z := Wᵒ[B]
  have hCompl := actualSymplecticSummand_isCompl_ortho B hAlt.isRefl W hW
  have hWU : W≤Uᵒ[B] := by rw [←hSplit]; exact le_sup_right
  have hUZ : U≤Z := fun u hu w hw↦hAlt.isRefl u w (hWU hw u hu)
  have hZInv (g:H) (x:E) (hx:x∈Z) : R g x∈Z := by
    intro w hw
    have hi : R g (R g⁻¹ w)=w := by
      change (R g * R g⁻¹) w=w
      rw [←map_mul,mul_inv_cancel,map_one]
      rfl
    change B w (R g x)=0
    rw [←hi,hPres]
    exact hx (R g⁻¹ w) (hWInv _ w hw)
  refine ⟨hCompl,?_⟩
  intro g x hx
  let d := R g x-x
  have hdZ : d∈Z := Z.sub_mem (hZInv g x hx) hx
  have hdU : d∈Uᵒ[B] := by
    intro u hu
    have hOne : B u (R g x)=B u x := by
      calc B u (R g x)=B (R g u) (R g x) := congrArg (fun y:E↦B y (R g x)) (hFixed g u hu).symm
           _=B u x := hPres g u x
    change B u (R g x-x)=0
    rw [map_sub,hOne,sub_self]
  have hdSum : d∈U⊔W := hSplit ▸ hdU
  obtain ⟨u,hu,w,hw,hew⟩ := Submodule.mem_sup.mp hdSum
  have hwZ : w∈Z := by
    have h := Z.sub_mem hdZ (hUZ hu)
    rw [←hew,add_sub_cancel_left] at h
    exact h
  have h0 : w=0 := Submodule.disjoint_def.mp hCompl.disjoint w hw hwZ
  have hdF : d∈U := by
    rw [h0,add_zero] at hew
    exact hew ▸ hu
  exact actualCompactPowerShear_fixes R x (hR x) g (hFixed g d hdF)

#print axioms actualCompactPowerShear_fixes
#print axioms actualCompactSymplecticComplement_fixes
end CannasHarness.Chapter28ActualCompactShearFixes
