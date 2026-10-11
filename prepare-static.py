"""Copy this dependency-free site's public assets to the hosting output."""
from pathlib import Path
import shutil
root = Path(__file__).resolve().parent
out = root / 'dist'
out.mkdir(exist_ok=True)
files = ['aurora.html','aurora.css','aurora-card.css','aurora-content.js','aurora-story.js','aurora-cad.js','index.html','favicon.svg','base.css','styles.css','showcase.css','app.js','wordmark.js','identity-motion.js','math-content.js','math-presentation.js','math-data.js','math-models.js','other-math-content.js','other-math-data.js','other-math-models.js','research-content.js','research-data.js','research-models.js','circle-packing.js','research.css','project-models.js','dot-scenes.js','dot-waves.js','point-renderer.js','project-mesh-data.js','pongping-mesh-data.js','pongping-models.js','pongping-replay-data.js','pongping-replay.js']
for name in files:
    shutil.copy2(root / name, out / name)
shutil.copytree(root / 'assets', out / 'assets', dirs_exist_ok=True)
shutil.copytree(root / 'papers', out / 'papers', dirs_exist_ok=True)
# Remove source documents deleted from the portfolio, including older build copies.
for copied in (out / 'papers').iterdir():
    if copied.is_file() and not (root / 'papers' / copied.name).exists():
        copied.unlink()
print(f'Prepared {len(files)} entry assets and {len(list((out / "papers").iterdir()))} source documents.')
