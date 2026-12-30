# Die Fenster des Anhangs in Lean

`Hodge.lean` verwendet ausschließlich Mathlib, Namensraum `AndanteFenster`. Geprüft mit Lean 4.35.0 und Mathlib [56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). Für einen lokalen, bereits gebauten Mathlib-Paketbestand lässt sich der Lauf im Ordner der Datei wiederholen.

```sh
PKG=/pfad/zum/projekt/.lake/packages
paths=$(printf '%s:' "$PKG"/*/.lake/build/lib/lean)
export LEAN_PATH="${paths%:}"
lean --version
git -C "$PKG/mathlib" rev-parse HEAD
lean -DwarningAsError=true Hodge.lean
```

Das Protokoll `Fenster.log` nennt die Axiome aller 20 Sätze. Verwendet werden `propext`, `Classical.choice` und `Quot.sound`.

## Aussage und Voraussetzungen

**I.** Aus (H1) und dem Test (H2) folgt für jedes Rechteck die Nullstellenzahl null. Die Breite wird pro Rechteck gewählt. `Box.cover` konstruiert um jeden Punkt des rechten Teilstreifens ein rationales Rechteck. `Data.critical_of_H2` verwendet zusätzlich das Zählkriterium und die Spiegelung. Die Gegenrichtung benötigt bei Nullstellenfreiheit auf dem Abschluss die Rouché-Bedingung für hinreichend kleine positive Breiten und den Grenzwert des Randfehlers null. Die Flussformel (H1) bleibt analytische Voraussetzung. Aus ihr allein folgt (H2) nicht.

**II und IV.** `Window.chord` beweist die Sehnenungleichung für beliebige endliche Summen nichtnegativ gewichteter Zelte zwischen Eintritt und Austritt. Eine Spitze im Inneren ist zulässig. `incompatible` schneidet häufigen Exzess und beide schließlich gültigen Schranken auf demselben Filter. Die arithmetische Konstruktion dieser Daten ist nicht enthalten.

**III und IX.** `fluxThree` isoliert die ganze Zahl drei aus dem vorgegebenen numerischen Intervall und der analytischen Fehlergrenze. `EM.budget` verifiziert die Abschätzung des steigenden Produkts und beider Restterme im Rechteck. Die Herleitung der Euler–Maclaurin- und Taylorreste und die Randmessungen sind eigene Eingaben. `EM.corner` zeigt am Eckpunkt 1/4 bei |F| > 0,414 und diesen beiden Restschranken, dass ein Fehler unter 2·10⁻¹² für F nach Multiplikation mit dem 257-Faktor bei gleichem Approximanten über 1/2 liegt. Der Beweis gilt für jeden Parameter c ≤ 1, insbesondere c = cos θ. Wird der Approximant ebenfalls multipliziert, gilt stattdessen `EM.carried`.

Die formalen Sätze spezialisieren die analytischen und arithmetischen Eingaben nicht auf einzelne Zetafunktionen.

## Zusammenführung

Anschluss.lean beweist sechs Aussagen zum Vergleich des Defizits, zur dyadischen Teleskopsumme und zum Grenzübergang. Die Messbarkeit, das Verschwinden des Endterms und die Gewichtsskalierung werden in den entsprechenden Aussagen vorausgesetzt.

AndanteFenster.lean importiert beide Dateien. Der Satz combinedWindow kombiniert die Sehnenschranke für das Zeltfenster mit einer nichtnegativen Zusatzmasse. Die beiden Endpunktschranken, die Lage der Knicke und alle Vorzeichen stehen in seiner Signatur.
