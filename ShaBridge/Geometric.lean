import ShaBridge.Points
import ShaBridge.Target

/-!
# Geometric points of `W` and of its abelian variety

`W` lives over `K : Type u`. Its model lives over an isomorphic field `k : Type`.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Modularity WeierstrassCurve Affine
open scoped Classical

namespace ShaBridge

universe u

variable {K : Type u} [Field K] {k : Type} [Field k]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic] (e : K →+* k)

/-- The Weierstrass equation over the small field. -/
def smallCurve : EC k :=
  letI : (WeierstrassCurve.map W e).IsElliptic := inferInstance
  ⟨WeierstrassCurve.map W e⟩

variable (θ : AlgebraicClosure K →+* AlgebraicClosure k)
  (hθ : ∀ x : K, θ (algebraMap K _ x) = algebraMap k _ (e x))

/-- Transport of affine points along `θ`. -/
def affineMap : (W⁄(AlgebraicClosure K)).Point →+
    ((smallCurve W e).map (algebraMap k (AlgebraicClosure k))).toAffine.Point :=
  letI : Algebra K (AlgebraicClosure k) := ((algebraMap k (AlgebraicClosure k)).comp e).toAlgebra
  Affine.Point.map (W' := W) (S := K) (F := AlgebraicClosure K) (K := AlgebraicClosure k)
    { θ with commutes' := hθ }

/-- Geometric points of `W`, as geometric points of its abelian variety. -/
def geom : (W⁄(AlgebraicClosure K)).Point →+
    (abVar (smallCurve W e)).Point (AlgebraicClosure k) :=
  ((pointEquiv (smallCurve W e) (AlgebraicClosure k)).toAddMonoidHom.comp
    (EC.affineEquiv _).symm.toAddMonoidHom).comp (affineMap W e θ hθ)

lemma geom_bijective (h : Function.Surjective θ) : Function.Bijective (geom W e θ hθ) := by
  refine ((pointEquiv _ _).bijective.comp (EC.affineEquiv _).symm.bijective).comp ⟨?_, ?_⟩
  · let : Algebra K (AlgebraicClosure k) :=
      ((algebraMap k (AlgebraicClosure k)).comp e).toAlgebra
    exact Affine.Point.map_injective _
  · rintro (_ | ⟨x, y, hxy⟩)
    · exact ⟨0, rfl⟩
    · obtain ⟨x, rfl⟩ := h x
      obtain ⟨y, rfl⟩ := h y
      let : Algebra K (AlgebraicClosure k) :=
        ((algebraMap k (AlgebraicClosure k)).comp e).toAlgebra
      let θ' : AlgebraicClosure K →ₐ[K] AlgebraicClosure k := { θ with commutes' := hθ }
      exact ⟨.some x y ((W.baseChange_nonsingular θ'.injective ..).mp hxy), rfl⟩

lemma geom_act (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K)
    (τ : AlgebraicClosure k →ₐ[k] AlgebraicClosure k) (h : ∀ x, θ (σ x) = τ (θ x))
    (P : (W⁄(AlgebraicClosure K)).Point) :
    geom W e θ hθ (Affine.Point.map (W' := W) σ P) =
      (abVar (smallCurve W e)).map τ (geom W e θ hθ P) := by
  change pointEquiv _ _ _ = (abVar _).map τ (pointEquiv _ _ _)
  rw [map_pointEquiv]
  congr 1
  rcases P with _ | ⟨x, y, hxy⟩
  · change (EC.affineEquiv _).symm 0 = ((EC.affineEquiv _).symm 0).mapTo _ _
    rw [map_zero, EC.Pt.mapTo_zero]
  · let : Algebra K (AlgebraicClosure k) :=
      ((algebraMap k (AlgebraicClosure k)).comp e).toAlgebra
    let θ' : AlgebraicClosure K →ₐ[K] AlgebraicClosure k := { θ with commutes' := hθ }
    let C := (smallCurve W e).map (algebraMap k (AlgebraicClosure k))
    have h₁ : C.toAffine.Nonsingular (θ x) (θ y) :=
      (W.baseChange_nonsingular θ'.injective x y).mpr hxy
    have h₂ : C.toAffine.Nonsingular (θ (σ x)) (θ (σ y)) :=
      (W.baseChange_nonsingular (θ'.comp σ).injective x y).mpr hxy
    have h₃ : C.toAffine.Nonsingular (τ (θ x)) (τ (θ y)) := by rwa [← h, ← h]
    have h₄ : C.affineEquiv.symm (.some (θ (σ x)) (θ (σ y)) h₂) =
        (C.affineEquiv.symm (.some (θ x) (θ y) h₁)).mapTo τ.toRingHom
          (algebraMap_map (smallCurve W e) τ) := by
      rw [affineEquiv_symm_some, affineEquiv_symm_some]
      refine Eq.trans ?_ (aff_mapTo C τ.toRingHom _ _ _ h₁.1 h₃.1).symm
      exact aff_congr C (h x) (h y) _ _
    exact h₄

end ShaBridge
